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
//!   with no arguments (a thread join; a string join takes a separator);
//! * in verified crates, every function with a `requires` clause
//!   ([`Requires`]), with the clause's text;
//! * every item definition ([`Def`]): functions, types, modules and struct
//!   fields, with the inline module and the impl or trait they belong to;
//! * the lines each function and `macro_rules!` macro spans ([`Extent`]).
//!
//! Items under `#[cfg(test)]` and files named `tests.rs` produce no markers,
//! no waits and no `requires`; their definitions are marked `test`.
use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use std::collections::BTreeSet;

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

/// A function in a verified crate with a `requires` clause.
#[derive(Debug, Clone)]
pub struct Requires {
    /// The inline modules it is in, outermost first.
    pub path: Vec<String>,
    /// The self type of its impl, or its trait.
    pub owner: Option<String>,
    pub name: String,
    /// A `spec` or `proof` function.
    pub ghost: bool,
    /// Visible to other crates: `pub` without a restriction, or a method of
    /// a public trait.
    pub public: bool,
    /// The clause without comments, whitespace collapsed ([`normalize`]).
    pub clause: String,
    pub line: usize,
}

/// An item definition.
#[derive(Debug, Clone)]
pub struct Def {
    /// `fn`, `struct`, `enum`, `union`, `trait`, `type`, `const`, `static`,
    /// `mod` or `field`.
    pub kind: &'static str,
    /// The inline modules it is in, outermost first.
    pub path: Vec<String>,
    /// The impl self type or trait of a function, or the struct of a field.
    pub owner: Option<String>,
    pub name: String,
    /// `pub` without a restriction.
    pub public: bool,
    /// Under `#[cfg(test)]` or in a test file.
    pub test: bool,
    /// A function with a `#[test]` attribute.
    pub is_test: bool,
    /// A function with an `#[ignore]` attribute: the test harness skips it.
    pub ignored: bool,
    /// A `spec` or `proof` function.
    pub ghost: bool,
    /// A function with an `ensures` or `returns` clause.
    pub ensures: bool,
    /// The `ensures` clause, split at its top-level commas ([`normalize`]d).
    pub post: Vec<String>,
    /// The parameters it borrows mutably ([`mut_params`]).
    pub muts: Vec<(String, BTreeSet<String>)>,
    /// The traits a type derives.
    pub derives: Vec<String>,
    /// The identifiers in a function's return type.
    pub ret: BTreeSet<String>,
    /// The name of a function's result in `-> (r: T)`.
    pub ret_name: Option<String>,
    /// The identifiers in a function's body: what it may call.
    pub uses: BTreeSet<String>,
    pub line: usize,
}

/// The lines of a function with a body, or of a `macro_rules!` macro
/// (named `name!`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extent {
    pub name: String,
    pub first: usize,
    pub last: usize,
}

/// An `impl Trait for Type` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitImpl {
    /// The last segment of the trait's path.
    pub trait_name: String,
    /// The last segment of the self type's path.
    pub self_ty: String,
    pub test: bool,
    pub line: usize,
    /// The line of the closing brace of its body.
    pub last: usize,
}

#[derive(Debug, Default)]
pub struct FileScan {
    pub markers: Vec<Marker>,
    pub allows: Vec<Allow>,
    pub waits: Vec<Wait>,
    pub requires: Vec<Requires>,
    pub defs: Vec<Def>,
    pub extents: Vec<Extent>,
    pub impls: Vec<TraitImpl>,
    /// `A as B` with identifiers on both sides: renaming imports, and
    /// casts. `(A, line)`.
    pub renames: Vec<(String, usize)>,
    /// The identifiers in `verus!` code of a verified crate outside every
    /// function body (`broadcast use`, `broadcast group`, constants).
    pub top_uses: BTreeSet<String>,
}

/// A public exec function of a verified crate that returns a `Result` or an
/// `Option`, has an `ensures`, and whose `ensures` says nothing about its
/// failures: no item names the result `r` except under `r matches Ok(..) ==>`
/// (or `r matches Some(Ok(..)) ==>`, `r is Ok ==>`, `r.is_ok() ==>`, and the
/// same with `Some`), so a body that always fails, or always returns `None`,
/// meets the contract. Names are compared as words;
/// `r == spec(..)` or `or_oom(view(r), ..)` says which errors occur. A
/// function with no `ensures` is in `checks/trust.txt` or implements a
/// trait whose contract is listed here.
pub fn partial(d: &Def) -> bool {
    let words = |p: &str| -> Vec<String> {
        p.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).map(String::from).collect()
    };
    let says_errors = |r: &str| {
        d.post.iter().any(|p| {
            let guarded = [
                format!("{r} matches Ok"),
                format!("{r} matches Some(Ok"),
                format!("{r} is Ok ==>"),
                format!("{r}.is_ok() ==>"),
                format!("{r} matches Some"),
                format!("{r} is Some ==>"),
                format!("{r}.is_some() ==>"),
            ]
            .iter()
            .any(|g| p.starts_with(g.as_str()) && p.contains("==>"));
            !guarded && words(p).iter().any(|w| w == r)
        })
    };
    d.kind == "fn"
        && d.public
        && !d.ghost
        && !d.test
        && d.ensures
        && (d.ret.contains("Result") || d.ret.contains("Option"))
        && !d.ret_name.as_deref().is_some_and(says_errors)
}

pub fn scan(src: &str, verified: bool, waits: bool, test_file: bool) -> Result<FileScan, String> {
    let ts: TokenStream = src.parse().map_err(|e| format!("lex error: {e:?}"))?;
    let mut w = Walker { src, verified, waits, out: FileScan::default() };
    let ctx =
        Ctx { in_verus: false, enclosing: None, test: test_file, path: Vec::new(), owner: None, implied_pub: false };
    w.level(&ts.into_iter().collect::<Vec<_>>(), &ctx);
    Ok(w.out)
}

/// Clause text as the lists hold it: `//` comments dropped, whitespace
/// collapsed to single spaces and removed inside brackets and before commas.
pub fn normalize(text: &str) -> String {
    let mut out = String::new();
    for l in text.lines() {
        out.push(' ');
        out.push_str(l.split("//").next().unwrap_or(""));
    }
    let mut s = out.split_whitespace().collect::<Vec<_>>().join(" ");
    for (from, to) in [("( ", "("), ("[ ", "["), (" )", ")"), (" ]", "]"), (" ,", ",")] {
        s = s.replace(from, to);
    }
    s.trim_end_matches(',').to_string()
}

#[derive(Clone)]
struct Ctx {
    in_verus: bool,
    /// The function whose body we are in.
    enclosing: Option<String>,
    test: bool,
    /// Inline modules, outermost first.
    path: Vec<String>,
    /// The impl self type or trait whose body we are in.
    owner: Option<String>,
    /// Functions here are public without `pub`: the body of a public trait
    /// or of a trait implementation.
    implied_pub: bool,
}

/// What the next brace group at this level is the body of.
enum Scope {
    Mod(String),
    /// The self type, and whether it is a trait implementation.
    Impl(String, bool),
    Trait(String, bool),
    Fields(String),
}

/// Specification clauses of a function signature.
const CLAUSES: &[&str] =
    &["requires", "ensures", "returns", "recommends", "decreases", "opens_invariants", "no_unwind", "default_ensures"];

struct Walker<'a> {
    src: &'a str,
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

/// The trait of `impl<..> Trait<..> for Type<..>`, from just after `impl`:
/// the last segment of its path. `None` for an inherent impl.
fn impl_trait(toks: &[TokenTree], i: usize) -> Option<String> {
    let mut j = skip_generics(toks, i);
    let mut last = None;
    while let Some(t) = toks.get(j) {
        match t {
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => return None,
            TokenTree::Ident(id) if id == "where" => return None,
            TokenTree::Ident(id) if id == "for" => return last,
            TokenTree::Ident(id) => {
                last = Some(id.to_string());
                j = skip_generics(toks, j + 1);
                continue;
            },
            _ => {},
        }
        j += 1;
    }
    None
}

/// The parameters of a parameter list that borrow mutably: each one's
/// name (`self` for a receiver) and the identifiers of its type (`Self`
/// for a receiver), if they include `mut`.
fn mut_params(ts: &[TokenTree]) -> Vec<(String, BTreeSet<String>)> {
    // Split at commas outside `<..>`; the `>` of `->` closes nothing.
    let mut params: Vec<&[TokenTree]> = Vec::new();
    let (mut depth, mut start) = (0usize, 0);
    for (k, t) in ts.iter().enumerate() {
        if let TokenTree::Punct(p) = t {
            match p.as_char() {
                '<' => depth += 1,
                '>' if !is_punct(ts.get(k.wrapping_sub(1)), '-') => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    params.extend(ts.get(start..k));
                    start = k + 1;
                },
                _ => {},
            }
        }
    }
    params.extend(ts.get(start..));
    let mut out = Vec::new();
    for p in params {
        // The pattern ends at the first lone `:` (not `::`).
        let colon = p.iter().enumerate().position(|(k, t)| {
            matches!(t, TokenTree::Punct(c) if c.as_char() == ':' && c.spacing() == Spacing::Alone)
                && !is_punct(p.get(k.wrapping_sub(1)), ':')
        });
        let (pat, ty) = match colon {
            Some(k) => (p.get(..k).unwrap_or(&[]), p.get(k + 1..).unwrap_or(&[])),
            None => (p, p),
        };
        let mut ids = Vec::new();
        idents_deep(ty.iter().cloned().collect(), &mut ids);
        let name = pat.iter().filter_map(|t| ident(Some(t))).find(|n| n != "mut" && n != "ref");
        let Some(name) = name else { continue };
        if colon.is_none() {
            // A receiver: only `&mut self` (or `&'a mut self`) borrows.
            if name != "self" || !is_punct(p.first(), '&') || !ids.iter().any(|i| i == "mut") {
                continue;
            }
            ids = vec![String::from("Self"), String::from("mut")];
        }
        if ids.iter().any(|i| i == "mut") {
            out.push((name, ids.into_iter().collect()));
        }
    }
    out
}

/// `pub` without a `(crate)`-style restriction.
fn unrestricted(header: &[String]) -> bool {
    header.iter().any(|h| h == "pub") && !header.iter().any(|h| h == RESTRICTED)
}

/// Pushed onto the header after `pub(..)`.
const RESTRICTED: &str = "pub(..)";
/// Pushed onto the header, before the trait's name, for each derived trait.
const DERIVE: &str = "derive ";
/// Pushed onto the header for `#[test]`.
const TEST_ATTR: &str = "#[test]";
/// Pushed onto the header for `#[ignore]` and `#[ignore = ".."]`.
const IGNORE_ATTR: &str = "#[ignore]";

impl Walker<'_> {
    fn def(&mut self, kind: &'static str, name: &str, header: &[String], ctx: &Ctx, test: bool, line: usize) {
        self.out.defs.push(Def {
            kind,
            path: ctx.path.clone(),
            owner: ctx.owner.clone(),
            name: name.to_string(),
            public: unrestricted(header),
            test: ctx.test || test,
            is_test: false,
            ignored: false,
            ghost: false,
            ensures: false,
            post: Vec::new(),
            muts: Vec::new(),
            derives: header.iter().filter_map(|h| h.strip_prefix(DERIVE)).map(str::to_string).collect(),
            ret: BTreeSet::new(),
            ret_name: None,
            uses: BTreeSet::new(),
            line,
        });
    }

    /// The named fields of a struct or union body.
    fn fields(&mut self, body: &proc_macro2::Group, owner: &str, ctx: &Ctx, test: bool) {
        let toks: Vec<TokenTree> = body.stream().into_iter().collect();
        for (k, t) in toks.iter().enumerate() {
            let colon = matches!(toks.get(k + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':' && p.spacing() == Spacing::Alone);
            if let (TokenTree::Ident(id), true) = (t, colon) {
                if !is_punct(toks.get(k.wrapping_sub(1)), ':') {
                    let ctx = Ctx { owner: Some(owner.to_string()), ..ctx.clone() };
                    let public = ident(toks.get(k.wrapping_sub(1))).as_deref() == Some("pub");
                    let header = if public { vec![String::from("pub")] } else { Vec::new() };
                    self.def("field", &id.to_string(), &header, &ctx, test, line(t));
                }
            }
        }
    }

    /// The source text from the start of `first` to the end of `last`.
    fn text(&self, first: &TokenTree, last: &TokenTree) -> String {
        let (a, b) = (first.span().byte_range().start, last.span().byte_range().end);
        normalize(self.src.get(a..b).unwrap_or(""))
    }

    /// The texts of `toks`, split at its commas.
    fn parts(&self, toks: &[TokenTree]) -> Vec<String> {
        toks.split(|t| is_punct(Some(t), ',')).filter_map(|p| Some(self.text(p.first()?, p.last()?))).collect()
    }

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
        let mut scope: Option<Scope> = None;
        let mut i = 0;
        while i < toks.len() {
            let t = &toks[i];
            let test = ctx.test || test_item;
            // Attributes: `#[..]` and `#![..]`.
            if is_punct(Some(t), '#') {
                let inner = is_punct(toks.get(i + 1), '!');
                let j = if inner { i + 2 } else { i + 1 };
                if let Some(g) = group(toks.get(j), Delimiter::Bracket) {
                    let a: Vec<TokenTree> = g.stream().into_iter().collect();
                    if let (Some("derive"), Some(TokenTree::Group(d))) = (ident(a.first()).as_deref(), a.get(1)) {
                        let mut ids = Vec::new();
                        idents_deep(d.stream(), &mut ids);
                        header.extend(ids.into_iter().map(|id| format!("{DERIVE}{id}")));
                    }
                    match (ident(a.first()).as_deref(), a.len()) {
                        (Some("test"), 1) => header.push(String::from(TEST_ATTR)),
                        (Some("ignore"), _) => header.push(String::from(IGNORE_ATTR)),
                        _ => {},
                    }
                    self.attr(g.stream(), inner, line(t), &mut pending, &mut test_item);
                    i = j + 1;
                    continue;
                }
            }
            match t {
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    if self.verified && ctx.in_verus && ctx.enclosing.is_none() {
                        self.out.top_uses.insert(s.clone());
                    }
                    let next = toks.get(i + 1);
                    let after_lifetime = is_punct(toks.get(i.wrapping_sub(1)), '\'');
                    match s.as_str() {
                        "verus" if is_punct(next, '!') => {
                            if let Some(g) = group(toks.get(i + 2), Delimiter::Brace) {
                                let inner = Ctx { in_verus: true, test, ..ctx.clone() };
                                self.level(&g.stream().into_iter().collect::<Vec<_>>(), &inner);
                                i += 3;
                                header.clear();
                                test_item = false;
                                scope = None;
                                continue;
                            }
                        },
                        "fn" => {
                            if let Some(name) = ident(next) {
                                self.flush(ctx, test, &mut pending, &name);
                                i = self.func(toks, i + 2, &name, &header, ctx, test);
                                header.clear();
                                test_item = false;
                                scope = None;
                                continue;
                            }
                        },
                        "macro_rules" if is_punct(next, '!') => {
                            if let (Some(name), Some(TokenTree::Group(g))) = (ident(toks.get(i + 2)), toks.get(i + 3)) {
                                let last = g.span().end().line;
                                self.out.extents.push(Extent { name: format!("{name}!"), first: line(t), last });
                            }
                        },
                        "struct" | "enum" | "union" | "trait" | "type" | "const" | "static" | "mod"
                            if !after_lifetime =>
                        {
                            if let Some(name) = ident(next).filter(|n| n != "fn") {
                                self.flush(ctx, test, &mut pending, &name);
                                let kind = match s.as_str() {
                                    "struct" => "struct",
                                    "enum" => "enum",
                                    "union" => "union",
                                    "trait" => "trait",
                                    "type" => "type",
                                    "const" => "const",
                                    "static" => "static",
                                    _ => "mod",
                                };
                                self.def(kind, &name, &header, ctx, test, line(t));
                                scope = match kind {
                                    "mod" => Some(Scope::Mod(name)),
                                    "trait" => Some(Scope::Trait(name, unrestricted(&header))),
                                    "struct" | "union" => Some(Scope::Fields(name)),
                                    _ => None,
                                };
                            }
                        },
                        "impl" => {
                            let name = impl_name(toks, i + 1);
                            self.flush(ctx, test, &mut pending, &name);
                            let of_trait = impl_trait(toks, i + 1);
                            if let (Some(trait_name), Some(self_ty)) = (&of_trait, name.strip_prefix("impl ")) {
                                self.out.impls.push(TraitImpl {
                                    trait_name: trait_name.clone(),
                                    self_ty: self_ty.to_string(),
                                    test,
                                    line: line(t),
                                    last: line(t),
                                });
                            }
                            scope = name.strip_prefix("impl ").map(|n| Scope::Impl(n.to_string(), of_trait.is_some()));
                        },
                        "as" => {
                            if let (Some(a), Some(_)) = (ident(toks.get(i.wrapping_sub(1))), ident(next)) {
                                self.out.renames.push((a, line(t)));
                            }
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
                    let mut inner = Ctx { test, ..ctx.clone() };
                    if g.delimiter() == Delimiter::Brace {
                        match scope.take() {
                            Some(Scope::Mod(name)) => {
                                inner.path.push(name);
                                inner.owner = None;
                                inner.implied_pub = false;
                            },
                            Some(Scope::Impl(name, of_trait)) => {
                                if let (true, Some(i)) = (of_trait, self.out.impls.last_mut()) {
                                    i.last = g.span().end().line;
                                }
                                inner.owner = Some(name);
                                inner.implied_pub = of_trait;
                            },
                            Some(Scope::Trait(name, public)) => {
                                inner.owner = Some(name);
                                inner.implied_pub = public;
                            },
                            Some(Scope::Fields(name)) => self.fields(g, &name, ctx, test),
                            None => {},
                        }
                    } else if g.delimiter() == Delimiter::Parenthesis
                        && ident(toks.get(i.wrapping_sub(1))).as_deref() == Some("pub")
                    {
                        header.push(String::from(RESTRICTED));
                    }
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
                        scope = None;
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
        // The open specification clause and its first token; the `requires`
        // and `ensures` parts.
        let mut open: Option<(String, usize)> = None;
        let (mut pre, mut post) = (Vec::new(), Vec::new());
        let mut end_clause = |open: &mut Option<(String, usize)>, end: usize| {
            if let Some((c, a)) = open.take() {
                let parts = self.parts(toks.get(a..end).unwrap_or(&[]));
                match c.as_str() {
                    "requires" => pre.extend(parts),
                    "ensures" => post.extend(parts),
                    _ => {},
                }
            }
        };
        // Past the parameter list; the depth in the generics before it.
        let (mut params, mut angle) = (false, 0usize);
        let mut muts = Vec::new();
        // In the return type, and its identifiers.
        let mut in_ret = false;
        let mut ret = Vec::new();
        let mut ret_name = None;
        while j < toks.len() {
            match &toks[j] {
                TokenTree::Punct(p) if p.as_char() == ';' => {
                    end_clause(&mut open, j);
                    j += 1;
                    break;
                },
                TokenTree::Punct(p) if !params && p.as_char() == '<' => angle += 1,
                TokenTree::Punct(p) if !params && p.as_char() == '>' && !is_punct(toks.get(j.wrapping_sub(1)), '-') => {
                    angle = angle.saturating_sub(1);
                },
                TokenTree::Punct(p) if p.as_char() == '-' && is_punct(toks.get(j + 1), '>') => {
                    returns_value = true;
                    // An arrow in the generics or a clause is a closure type's.
                    in_ret = params && open.is_none();
                },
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
                    // `f.requires(..)` and `f.ensures(..)` are expressions.
                    if (CLAUSES.contains(&s.as_str()) && !is_punct(toks.get(j.wrapping_sub(1)), '.')) || s == "where" {
                        in_ret = false;
                        end_clause(&mut open, j);
                        open = Some((s, j + 1));
                    } else if in_ret {
                        ret.push(s);
                    }
                },
                TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                    // After an operator (`==> { &&& .. }`) a brace is a block
                    // in the clause. The body follows a comma or an operand.
                    let operand = match toks.get(j.wrapping_sub(1)) {
                        Some(TokenTree::Punct(p)) => p.as_char() == ',',
                        _ => true,
                    };
                    let in_clause = !operand && open.as_ref().is_some_and(|(c, _)| c != "where");
                    if clause_brace {
                        clause_brace = false;
                    } else if !in_clause {
                        end_clause(&mut open, j);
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
                    if !params && angle == 0 && g.delimiter() == Delimiter::Parenthesis {
                        params = true;
                        muts = mut_params(&ts);
                    }
                    if in_ret {
                        let ts: Vec<TokenTree> = g.stream().into_iter().collect();
                        if ret.is_empty()
                            && g.delimiter() == Delimiter::Parenthesis
                            && is_punct(ts.get(1), ':')
                            && !is_punct(ts.get(2), ':')
                        {
                            ret_name = ident(ts.first());
                        }
                        idents_deep(g.stream(), &mut ret);
                    }
                },
                _ => {},
            }
            j += 1;
        }
        end_clause(&mut open, j);
        if ctx.in_verus && !ghost && public && returns_value && !has_ensures {
            self.mark(ctx, test, "no_ensures", name, line0);
        }
        let test = ctx.test || test;
        let reachable = unrestricted(header) || ctx.implied_pub;
        if self.verified && ctx.in_verus && !test && !pre.is_empty() {
            self.out.requires.push(Requires {
                path: ctx.path.clone(),
                owner: ctx.owner.clone(),
                name: name.to_string(),
                ghost,
                public: reachable,
                clause: pre.join(", "),
                line: line0,
            });
        }
        self.out.defs.push(Def {
            kind: "fn",
            path: ctx.path.clone(),
            owner: ctx.owner.clone(),
            name: name.to_string(),
            public: reachable,
            test,
            is_test: header.iter().any(|h| h == TEST_ATTR),
            ignored: header.iter().any(|h| h == IGNORE_ATTR),
            ghost,
            ensures: has_ensures,
            post,
            muts,
            derives: Vec::new(),
            ret: ret.into_iter().collect(),
            ret_name,
            uses: BTreeSet::new(),
            line: line0,
        });
        if let Some(b) = body {
            if let Some(d) = self.out.defs.last_mut() {
                let mut ids = Vec::new();
                idents_deep(b.stream(), &mut ids);
                d.uses = ids.into_iter().collect();
            }
            self.out.extents.push(Extent { name: name.to_string(), first: line0, last: b.span().end().line });
            let inner = Ctx {
                in_verus: ctx.in_verus,
                enclosing: Some(name.to_string()),
                test,
                path: ctx.path.clone(),
                owner: None,
                implied_pub: false,
            };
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

    #[test]
    fn finds_requires_with_owner_path_and_visibility() {
        let src = r#"
            verus! {
                pub fn a(x: u8)
                    requires
                        x < 10, // a comment
                        f.requires((x,)),
                    ensures true
                { }
                pub(crate) fn b(x: u8) requires x > 0 { }
                pub proof fn lemma_c(x: int) requires x > 0 ensures x >= 1 { }
                fn d(f: F) { assert(f.requires((1u8,))); }
                mod m {
                    impl Pool { pub fn fill(&mut self, p: u64) requires old(self).wf() { } }
                    impl Storage for Tree { fn apply(&self) requires self.wf() { } }
                }
                #[cfg(test)]
                mod tests { pub fn t(x: u8) requires x > 0 { } }
            }
        "#;
        let s = scan(src, true, false, false).unwrap();
        // Module path, owner, name, ghost, public, clause.
        type Row<'a> = (Vec<String>, Option<String>, &'a str, bool, bool, &'a str);
        let got: Vec<Row> = s
            .requires
            .iter()
            .map(|r| (r.path.clone(), r.owner.clone(), r.name.as_str(), r.ghost, r.public, r.clause.as_str()))
            .collect();
        let m = vec![String::from("m")];
        assert_eq!(
            got,
            vec![
                (vec![], None, "a", false, true, "x < 10, f.requires((x,))"),
                (vec![], None, "b", false, false, "x > 0"),
                (vec![], None, "lemma_c", true, true, "x > 0"),
                (m.clone(), Some("Pool".into()), "fill", false, true, "old(self).wf()"),
                (m, Some("Tree".into()), "apply", false, true, "self.wf()"),
            ]
        );
        // Outside a verified crate nothing is a `requires`.
        assert!(scan(src, false, false, false).unwrap().requires.is_empty());
    }

    #[test]
    fn records_contracts_borrows_and_return_types() {
        let src = r#"
            verus! {
                #[derive(Clone, Default)]
                pub struct Pool { pub cap: usize, frames: Vec<u8> }
                impl Pool {
                    pub fn new() -> (r: Self) ensures r.wf(), r.size() == 0 { }
                    pub fn len(&self) -> (r: usize) ensures r == 0 { }
                    pub fn get(&self) -> (r: Result<u8, E>) ensures r matches Ok(v) ==> { &&& v > 0 &&& v < 9 }, r is Ok { }
                    pub fn victim<F: Fn(&Arc<Leaf>) -> bool>(&mut self, f: &F) -> (r: Option<usize>)
                        ensures final(self).wf(),
                    { }
                    pub fn swap(a: &mut Pool, b: &mut Vec<Pool>, c: &Pool) where F: Fn() -> Pool { }
                }
            }
        "#;
        let s = scan(src, true, false, false).unwrap();
        let def = |name: &str| s.defs.iter().find(|d| d.name == name).unwrap();
        let set = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<BTreeSet<String>>();
        assert_eq!(def("Pool").derives, vec!["Clone", "Default"]);
        assert!(def("cap").public && def("cap").kind == "field" && !def("frames").public);
        assert_eq!(def("new").post, vec!["r.wf()", "r.size() == 0"]);
        assert_eq!(def("new").ret, set(&["r", "Self"]));
        assert!(def("len").muts.is_empty());
        // A block after an operator belongs to the clause, not the body.
        assert_eq!(def("get").post.len(), 2);
        assert_eq!(def("get").post.last().map(String::as_str), Some("r is Ok"));
        // The generics' parameter list and arrow are not the function's.
        assert_eq!(def("victim").muts, vec![(String::from("self"), set(&["Self", "mut"]))]);
        assert_eq!(def("victim").ret, set(&["r", "Option", "usize"]));
        assert_eq!(def("victim").post, vec!["final(self).wf()"]);
        let swap = def("swap");
        assert_eq!(
            swap.muts,
            vec![(String::from("a"), set(&["mut", "Pool"])), (String::from("b"), set(&["mut", "Vec", "Pool"]))]
        );
        // The arrow in a `where` clause is not a return type.
        assert!(swap.ret.is_empty());
        assert_eq!(def("new").ret_name.as_deref(), Some("r"));
        assert_eq!(swap.ret_name, None);
    }

    #[test]
    fn finds_contracts_that_hold_only_on_success() {
        let src = r#"
            verus! {
                pub fn a(x: u8) -> (r: Result<u8, E>) ensures r matches Ok(v) ==> v > x, x > 0 { }
                pub fn b(x: u8) -> (r: Option<Result<u8, E>>) ensures r matches Some(Ok(v)) ==> v > x { }
                pub fn c(x: u8) -> (r: Result<u8, E>) ensures r == spec(x) { }
                pub fn d(x: u8) -> (r: Result<u8, E>) ensures or_oom(view(r), spec(x)) { }
                pub fn e(x: u8) -> (r: Result<u8, E>) ensures r matches Ok(v) ==> v > x, r is Ok { }
                pub fn f(x: u8) -> (rr: Result<u8, E>) ensures rr matches Ok(v) ==> v == r { }
                pub fn g(x: u8) -> Result<u8, E> ensures x > 0 { }
                pub fn h(x: u8) -> (r: Option<u8>) ensures r matches Some(v) ==> v > x { }
                pub fn i(x: u8) -> (r: Result<u8, E>) { }
                fn j(x: u8) -> (r: Result<u8, E>) ensures r matches Ok(v) ==> v > x { }
                pub proof fn k(x: u8) -> (r: Result<u8, E>) ensures r matches Ok(v) ==> v > x { }
                pub fn l(x: u8) -> (r: Option<u8>) ensures r is Some ==> r->0 > x { }
                pub fn m(x: u8) -> (r: Option<u8>) ensures r is Some <==> x > 0 { }
            }
        "#;
        let s = scan(src, true, false, false).unwrap();
        let got: Vec<&str> = s.defs.iter().filter(|d| partial(d)).map(|d| d.name.as_str()).collect();
        assert_eq!(got, vec!["a", "b", "f", "g", "h", "l"]);
    }

    #[test]
    fn records_function_and_macro_extents() {
        let src = "fn a() {\n    b();\n}\nmacro_rules! m {\n    () => {};\n}\nfn c() {}\n";
        let s = scan(src, false, false, false).unwrap();
        let ext = |n: &str, f: usize, l: usize| Extent { name: n.to_string(), first: f, last: l };
        assert_eq!(s.extents, vec![ext("a", 1, 3), ext("m!", 4, 6), ext("c", 7, 7)]);
    }

    #[test]
    fn records_test_attributes_and_impl_ends() {
        let src = "#[test]\nfn a() {}\n#[test]\n#[ignore = \"slow\"]\nfn b() {}\n#[test_case(1)]\nfn c() {}\n\
                   impl Pages for Cache {\n    fn load(&self) {}\n}\n";
        let s = scan(src, false, false, true).unwrap();
        let got: Vec<(&str, bool, bool)> = s.defs.iter().map(|d| (d.name.as_str(), d.is_test, d.ignored)).collect();
        assert_eq!(got, vec![("a", true, false), ("b", true, true), ("c", false, false), ("load", false, false)]);
        assert_eq!((s.impls[0].line, s.impls[0].last), (8, 10));
    }
}
