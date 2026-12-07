//! Token-level scan of a Rust source file, `verus!` bodies included.
//!
//! Tools built on a Rust grammar (syn, tree-sitter, ast-grep) see the body
//! of `verus! { ... }` as an opaque token tree, so they cannot find
//! `assume(..)` or `#[verifier::external_body]` inside it. This scanner
//! walks raw token trees instead. It finds:
//!
//! * trust markers in verified crates ([`Marker`]): trusted verifier
//!   attributes, `assume_specification`, `assume(..)`, `admit(..)`,
//!   `assume_new`, `unsafe`, functions outside `verus!`, and public exec
//!   functions inside `verus!` that return a value (or take `&mut`) but
//!   state no `ensures`/`returns`;
//! * every `allow`/`expect` lint attribute ([`Allow`]);
//! * in files scanned for waits, every blocking call ([`Wait`]): a call
//!   named `wait`, `recv`, `park` or one of their variants, or `join()`
//!   with no arguments (a thread join; a string join takes a separator).
//!
//! Items under `#[cfg(test)]` and files named `tests.rs` produce no markers
//! and no waits.
use proc_macro2::{Delimiter, TokenStream, TokenTree};

/// Calls that block until another thread acts.
const BLOCKING: &[&str] = &[
    "wait",
    "wait_while",
    "wait_timeout",
    "wait_timeout_while",
    "recv",
    "recv_timeout",
    "recv_deadline",
    "join",
    "park",
    "park_timeout",
];

/// Verifier attributes that make Verus trust instead of check.
const TRUSTED_ATTRS: &[&str] = &[
    "external_body",
    "external",
    "external_fn_specification",
    "external_type_specification",
    "external_trait_specification",
    "external_trait_extension",
    "exec_allows_no_decreases_clause",
];

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Marker {
    pub kind: String,
    /// The function (or type) the marker belongs to.
    pub item: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct Allow {
    /// `true` for `#![...]`.
    pub inner: bool,
    /// Lint paths, e.g. `clippy::ptr_arg`, sorted.
    pub lints: Vec<String>,
    pub line: usize,
}

/// A blocking call: someone waits here for another thread.
#[derive(Debug, Clone)]
pub struct Wait {
    /// The call, e.g. `recv()`.
    pub call: String,
    /// The function it is in.
    pub item: String,
    pub line: usize,
}

#[derive(Debug, Default)]
pub struct FileScan {
    pub markers: Vec<Marker>,
    pub allows: Vec<Allow>,
    pub waits: Vec<Wait>,
}

pub fn scan(src: &str, verified: bool, waits: bool, test_file: bool) -> Result<FileScan, String> {
    let ts: TokenStream = src.parse().map_err(|e| format!("lex error: {e:?}"))?;
    let mut w = Walker { verified, waits, out: FileScan::default() };
    w.level(&ts.into_iter().collect::<Vec<_>>(), &Ctx { in_verus: false, enclosing: None, test: test_file });
    Ok(w.out)
}

#[derive(Clone)]
struct Ctx {
    in_verus: bool,
    /// The function whose body we are in.
    enclosing: Option<String>,
    test: bool,
}

struct Walker {
    verified: bool,
    waits: bool,
    out: FileScan,
}

fn line(t: &TokenTree) -> usize {
    t.span().start().line
}

fn is_punct(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

fn ident(t: Option<&TokenTree>) -> Option<String> {
    match t {
        Some(TokenTree::Ident(i)) => Some(i.to_string()),
        _ => None,
    }
}

fn group(t: Option<&TokenTree>, d: Delimiter) -> Option<&proc_macro2::Group> {
    match t {
        Some(TokenTree::Group(g)) if g.delimiter() == d => Some(g),
        _ => None,
    }
}

fn idents_deep(ts: TokenStream, out: &mut Vec<String>) {
    for t in ts {
        match t {
            TokenTree::Ident(i) => out.push(i.to_string()),
            TokenTree::Group(g) => idents_deep(g.stream(), out),
            _ => {},
        }
    }
}

/// Skip a balanced `<...>` starting at `toks[i]` (if it is `<`).
fn skip_generics(toks: &[TokenTree], mut i: usize) -> usize {
    if !is_punct(toks.get(i), '<') {
        return i;
    }
    let mut depth = 0i32;
    while i < toks.len() {
        if is_punct(toks.get(i), '<') {
            depth += 1;
        } else if is_punct(toks.get(i), '>') && !is_punct(toks.get(i.wrapping_sub(1)), '-') {
            depth -= 1;
            if depth == 0 {
                return i + 1;
            }
        }
        i += 1;
    }
    i
}

/// The self type of `impl<..> [Trait for] Type<..> {`, from just after `impl`.
fn impl_name(toks: &[TokenTree], i: usize) -> String {
    let mut j = skip_generics(toks, i);
    let mut last = String::from("?");
    while j < toks.len() {
        match &toks[j] {
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => break,
            TokenTree::Ident(id) => {
                let s = id.to_string();
                if s == "where" {
                    break;
                }
                if s == "for" {
                    last = String::from("?");
                } else {
                    last = s;
                }
                j = skip_generics(toks, j + 1);
                continue;
            },
            _ => {},
        }
        j += 1;
    }
    format!("impl {last}")
}

impl Walker {
    fn mark(&mut self, ctx: &Ctx, test: bool, kind: &str, item: &str, line: usize) {
        if self.verified && !ctx.test && !test {
            self.out.markers.push(Marker { kind: kind.to_string(), item: item.to_string(), line });
        }
    }

    fn flush(&mut self, ctx: &Ctx, test: bool, pending: &mut Vec<(String, usize)>, item: &str) {
        for (k, l) in std::mem::take(pending) {
            self.mark(ctx, test, &k, item, l);
        }
    }

    /// One level of token trees (a file, or the inside of a group).
    fn level(&mut self, toks: &[TokenTree], ctx: &Ctx) {
        let mut pending: Vec<(String, usize)> = Vec::new();
        let mut header: Vec<String> = Vec::new();
        // The current item is under `#[cfg(test)]`.
        let mut test_item = false;
        let mut i = 0;
        while i < toks.len() {
            let t = &toks[i];
            let test = ctx.test || test_item;
            // Attributes: `#[..]` and `#![..]`.
            if is_punct(Some(t), '#') {
                let inner = is_punct(toks.get(i + 1), '!');
                let j = if inner { i + 2 } else { i + 1 };
                if let Some(g) = group(toks.get(j), Delimiter::Bracket) {
                    self.attr(g.stream(), inner, line(t), &mut pending, &mut test_item);
                    i = j + 1;
                    continue;
                }
            }
            match t {
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    let next = toks.get(i + 1);
                    let after_lifetime = is_punct(toks.get(i.wrapping_sub(1)), '\'');
                    match s.as_str() {
                        "verus" if is_punct(next, '!') => {
                            if let Some(g) = group(toks.get(i + 2), Delimiter::Brace) {
                                let inner = Ctx { in_verus: true, enclosing: ctx.enclosing.clone(), test };
                                self.level(&g.stream().into_iter().collect::<Vec<_>>(), &inner);
                                i += 3;
                                header.clear();
                                test_item = false;
                                continue;
                            }
                        },
                        "fn" => {
                            if let Some(name) = ident(next) {
                                self.flush(ctx, test, &mut pending, &name);
                                i = self.func(toks, i + 2, &name, &header, ctx, test);
                                header.clear();
                                test_item = false;
                                continue;
                            }
                        },
                        "struct" | "enum" | "union" | "trait" | "type" | "const" | "static" | "mod"
                            if !after_lifetime =>
                        {
                            if let Some(name) = ident(next).filter(|n| n != "fn") {
                                self.flush(ctx, test, &mut pending, &name);
                            }
                        },
                        "impl" => {
                            let name = impl_name(toks, i + 1);
                            self.flush(ctx, test, &mut pending, &name);
                        },
                        "assume_specification" => {
                            let j = skip_generics(toks, i + 1);
                            let path = group(toks.get(j), Delimiter::Bracket)
                                .map(|g| g.stream().to_string().replace(' ', ""))
                                .unwrap_or_else(|| String::from("?"));
                            self.mark(ctx, test, "assume_specification", &path, line(t));
                        },
                        "assume" | "admit" if ctx.in_verus && group(next, Delimiter::Parenthesis).is_some() => {
                            let item = ctx.enclosing.clone().unwrap_or_else(|| String::from("?"));
                            self.mark(ctx, test, &format!("{s}()"), &item, line(t));
                        },
                        name if self.waits && !test && BLOCKING.contains(&name) => {
                            let call = group(next, Delimiter::Parenthesis)
                                .filter(|g| !matches!(name, "join" | "park") || g.stream().is_empty());
                            if call.is_some() {
                                let item = ctx.enclosing.clone().unwrap_or_else(|| String::from("?"));
                                self.out.waits.push(Wait { call: format!("{name}()"), item, line: line(t) });
                            }
                        },
                        "assume_new" => {
                            let item = ctx.enclosing.clone().unwrap_or_else(|| String::from("?"));
                            self.mark(ctx, test, "assume_new", &item, line(t));
                        },
                        "unsafe" => match &ctx.enclosing {
                            Some(e) => {
                                let e = e.clone();
                                self.mark(ctx, test, "unsafe", &e, line(t));
                            },
                            None => pending.push((String::from("unsafe"), line(t))),
                        },
                        _ => {},
                    }
                    header.push(s);
                },
                TokenTree::Group(g) => {
                    let inner = Ctx { test, ..ctx.clone() };
                    self.level(&g.stream().into_iter().collect::<Vec<_>>(), &inner);
                    if g.delimiter() == Delimiter::Brace {
                        header.clear();
                        test_item = false;
                    }
                },
                TokenTree::Punct(p) => {
                    if p.as_char() == ';' {
                        header.clear();
                        test_item = false;
                    }
                },
                TokenTree::Literal(_) => {},
            }
            i += 1;
        }
        let item = ctx.enclosing.clone().unwrap_or_else(|| String::from("?"));
        let test = ctx.test || test_item;
        self.flush(ctx, test, &mut pending, &item);
    }

    /// A function from just after its name. Returns the index after it.
    fn func(
        &mut self,
        toks: &[TokenTree],
        mut j: usize,
        name: &str,
        header: &[String],
        ctx: &Ctx,
        test: bool,
    ) -> usize {
        let ghost = header.iter().any(|h| h == "spec" || h == "proof");
        let public = header.iter().any(|h| h == "pub");
        let line0 = toks.get(j.wrapping_sub(1)).map(line).unwrap_or(0);
        if !ctx.in_verus {
            self.mark(ctx, test, "unverified_fn", name, line0);
        }
        let (mut returns_value, mut has_ensures) = (false, false);
        // A brace group that belongs to `match`/`if`/`else` inside a
        // specification clause is not the body.
        let mut clause_brace = false;
        let mut body = None;
        while j < toks.len() {
            match &toks[j] {
                TokenTree::Punct(p) if p.as_char() == ';' => {
                    j += 1;
                    break;
                },
                TokenTree::Punct(p) if p.as_char() == '-' && is_punct(toks.get(j + 1), '>') => returns_value = true,
                TokenTree::Punct(p) if p.as_char() == '&' && ident(toks.get(j + 1)).as_deref() == Some("mut") => {
                    returns_value = true
                },
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    match s.as_str() {
                        "ensures" | "returns" => has_ensures = true,
                        "match" | "if" | "else" => clause_brace = true,
                        _ => {},
                    }
                },
                TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                    if clause_brace {
                        clause_brace = false;
                    } else {
                        body = Some(g.clone());
                        j += 1;
                        break;
                    }
                },
                TokenTree::Group(g) => {
                    // Parameter lists can hold `&mut` too.
                    let ts: Vec<TokenTree> = g.stream().into_iter().collect();
                    if ts.windows(2).any(|w| is_punct(w.first(), '&') && ident(w.get(1)).as_deref() == Some("mut")) {
                        returns_value = true;
                    }
                },
                _ => {},
            }
            j += 1;
        }
        if ctx.in_verus && !ghost && public && returns_value && !has_ensures {
            self.mark(ctx, test, "no_ensures", name, line0);
        }
        if let Some(b) = body {
            let inner = Ctx { in_verus: ctx.in_verus, enclosing: Some(name.to_string()), test: ctx.test || test };
            self.level(&b.stream().into_iter().collect::<Vec<_>>(), &inner);
        }
        j
    }

    fn attr(
        &mut self,
        ts: TokenStream,
        inner: bool,
        line: usize,
        pending: &mut Vec<(String, usize)>,
        test_item: &mut bool,
    ) {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        let Some(first) = ident(toks.first()) else { return };
        match first.as_str() {
            "cfg" => {
                if let Some(g) = group(toks.get(1), Delimiter::Parenthesis) {
                    if g.stream().to_string() == "test" {
                        *test_item = true;
                    }
                }
            },
            "verifier" => {
                let mut ids = Vec::new();
                for t in &toks[1..] {
                    match t {
                        TokenTree::Ident(i) => ids.push(i.to_string()),
                        TokenTree::Group(g) => idents_deep(g.stream(), &mut ids),
                        _ => {},
                    }
                }
                for id in ids {
                    if TRUSTED_ATTRS.contains(&id.as_str()) {
                        pending.push((format!("verifier::{id}"), line));
                    }
                }
            },
            "allow" | "expect" => {
                let Some(g) = group(toks.get(1), Delimiter::Parenthesis) else { return };
                let mut lints = Vec::new();
                let mut cur = String::new();
                let mut skip = false;
                for t in g.stream() {
                    match &t {
                        TokenTree::Punct(p) if p.as_char() == ',' => {
                            if !skip && !cur.is_empty() {
                                lints.push(std::mem::take(&mut cur));
                            }
                            cur.clear();
                            skip = false;
                        },
                        TokenTree::Punct(p) if p.as_char() == '=' => skip = true,
                        TokenTree::Punct(p) if p.as_char() == ':' => cur.push(':'),
                        TokenTree::Ident(i) => cur.push_str(&i.to_string()),
                        _ => {},
                    }
                }
                if !skip && !cur.is_empty() {
                    lints.push(cur);
                }
                lints.sort();
                self.out.allows.push(Allow { inner, lints, line });
            },
            _ => {},
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<(String, String)> {
        let s = scan(src, true, false, false).unwrap();
        s.markers.into_iter().map(|m| (m.kind, m.item)).collect()
    }

    #[test]
    fn finds_markers_inside_verus() {
        let src = r#"
            verus! {
                #[verifier::external_body]
                pub fn a(x: u8) -> (r: u8) ensures r == x { x }
                pub fn b(x: u8) -> u8 { proof { assume(false); } x }
                pub fn c(x: u8) -> (r: u8) ensures r == match x { 0 => 0u8, _ => x } { x }
                pub open spec fn s(x: int) -> int { x }
                pub assume_specification<T> [ std::mem::swap::<T> ] (a: &mut T, b: &mut T);
            }
            fn outside() { unsafe { } }
            #[cfg(test)]
            mod tests { fn t() { unsafe { } } }
        "#;
        assert_eq!(
            kinds(src),
            vec![
                ("verifier::external_body".into(), "a".into()),
                ("no_ensures".into(), "b".into()),
                ("assume()".into(), "b".into()),
                ("assume_specification".into(), "std::mem::swap::<T>".into()),
                ("unverified_fn".into(), "outside".into()),
                ("unsafe".into(), "outside".into()),
            ]
        );
    }

    #[test]
    fn unsafe_fn_belongs_to_the_next_item() {
        assert_eq!(
            kinds("unsafe fn f() {}"),
            vec![("unsafe".into(), "f".into()), ("unverified_fn".into(), "f".into())]
        );
    }

    #[test]
    fn allows_are_recorded_with_lints_sorted() {
        let s =
            scan("#![allow(clippy::b, clippy::a, reason = \"x\")] #[expect(dead_code)] fn f() {}", false, false, false)
                .unwrap();
        assert_eq!(s.allows.len(), 2);
        assert!(s.allows[0].inner);
        assert_eq!(s.allows[0].lints, vec!["clippy::a", "clippy::b"]);
        assert_eq!(s.allows[1].lints, vec!["dead_code"]);
    }

    #[test]
    fn finds_blocking_calls_not_string_joins() {
        let src = r#"
            fn a(rx: R, cv: C, g: G, h: H) {
                let _ = rx.recv();
                let g = cv.wait(g);
                let _ = h.join();
                let _ = v.join(", ");
                let _ = rx.try_recv();
                std::thread::park();
            }
            fn wait(cv: C) {}
            #[cfg(test)]
            mod tests { fn t(rx: R) { rx.recv(); } }
        "#;
        let s = scan(src, false, true, false).unwrap();
        let got: Vec<(String, String)> = s.waits.into_iter().map(|w| (w.item, w.call)).collect();
        let want = [("a", "recv()"), ("a", "wait()"), ("a", "join()"), ("a", "park()")];
        assert_eq!(got, want.map(|(i, c)| (i.to_string(), c.to_string())));
    }
}
