//! Does a run-time check guard a call? A `check` cover in
//! `checks/hypotheses.txt` (hyp.rs) says that the glue calls a function
//! that checks the precondition at run time; this module decides whether
//! each guarded call runs only after the check passed.
//!
//! The check's return type says how it passes ([`Pass`]): a check that
//! returns `bool` passes with `true`, one that returns a `Result` or an
//! `Option` with `Ok` or `Some`. The analysis reads the tokens of one
//! function's body. A call (a *site*) is guarded when either holds:
//!
//! * a block that holds the site has an earlier statement that is a gate:
//!   * for a `bool`: `if !check(..) { .. }` whose block has a statement
//!     that starts with `return`, `break`, `continue`, `panic!` or
//!     `unreachable!`; the negated call may be one of the condition's `||`
//!     alternatives, and an `else` may follow;
//!   * for a `bool`: `assert!(check(..))`, where the call may be one of the
//!     `&&` terms;
//!   * for a `Result` or an `Option`: `let Some(..) = check(..) else { ..
//!     };` (or `Ok(..)`);
//!   * for a `Result` or an `Option`: `check(..)?;` or `let .. =
//!     check(..)?;`, also through one `.map_err(..)`, `.ok_or(..)` or
//!     `.ok_or_else(..)`;
//! * for a `bool`, the site is in the first block of `if check(..) { .. }`
//!   (or `else if`), where the call may be one of the condition's `&&`
//!   terms.
//!
//! A gate in a block runs before every later statement of that block, and
//! leaves the block when the check fails, so it dominates every site in
//! those statements, closures included. A call `check(..)` is the check's
//! name and its arguments, after nothing or after a path or receiver made
//! of names, `::` and `.`.
//!
//! Limits. Names are not resolved: any function with the check's name
//! counts. The rule does not compare the check's arguments with the
//! guarded call's, nor see a change to them in between; review does. The
//! rest is on the safe side: a gate inside a macro's arguments does not
//! count, other shapes (`match`, `while`, `!(..)`, a receiver with a call
//! in it) do not count, and a site in a nested function belongs to that
//! function, not to the one around it.
use proc_macro2::{Delimiter, Group, Spacing, TokenStream, TokenTree};

type Toks = Vec<TokenTree>;

/// How a check says that it passed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pass {
    /// It returns `true`.
    True,
    /// It returns `Ok(..)` or `Some(..)`.
    Ok,
}

fn toks(ts: TokenStream) -> Toks {
    ts.into_iter().collect()
}

fn line(t: &TokenTree) -> usize {
    t.span().start().line
}

fn is_ident(t: Option<&TokenTree>, s: &str) -> bool {
    matches!(t, Some(TokenTree::Ident(i)) if i == s)
}

fn is_punct(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

fn brace(t: Option<&TokenTree>) -> Option<&Group> {
    match t {
        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => Some(g),
        _ => None,
    }
}

fn paren(t: Option<&TokenTree>) -> bool {
    matches!(t, Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
}

/// `ts` split at its top-level `||` (`op` is `'|'`) or `&&` (`'&'`).
fn split_op(ts: &[TokenTree], op: char) -> Vec<&[TokenTree]> {
    let mut out = Vec::new();
    let (mut start, mut i) = (0, 0);
    while i < ts.len() {
        let joint =
            matches!(ts.get(i), Some(TokenTree::Punct(p)) if p.as_char() == op && p.spacing() == Spacing::Joint);
        if joint && is_punct(ts.get(i + 1), op) {
            out.push(ts.get(start..i).unwrap_or_default());
            start = i + 2;
            i += 2;
        } else {
            i += 1;
        }
    }
    out.push(ts.get(start..).unwrap_or_default());
    out
}

/// `ts` is a call of `name`: `name(..)`, after nothing or after a path or
/// receiver made of names, `::` and `.`.
fn is_call(ts: &[TokenTree], name: &str) -> bool {
    let [prefix @ .., TokenTree::Ident(f), args] = ts else { return false };
    let plain = |t: &TokenTree| matches!(t, TokenTree::Ident(_)) || is_punct(Some(t), ':') || is_punct(Some(t), '.');
    f == name
        && paren(Some(args))
        && prefix.iter().all(plain)
        && (prefix.is_empty() || is_punct(prefix.last(), ':') || is_punct(prefix.last(), '.'))
}

/// The index of the `=` of `let PAT = EXPR` in `ts` (which starts after
/// `let`): the first top-level lone `=` (not `==`, `<=`, `=>`, `+=`, ...).
fn assign(ts: &[TokenTree]) -> Option<usize> {
    (0..ts.len()).find(|&k| {
        let prev_joint = matches!(k.checked_sub(1).and_then(|p| ts.get(p)), Some(TokenTree::Punct(p)) if p.spacing() == Spacing::Joint);
        matches!(ts.get(k), Some(TokenTree::Punct(p)) if p.as_char() == '=' && p.spacing() == Spacing::Alone) && !prev_joint
    })
}

/// The index after a statement that ends with a block (`if`, `match`,
/// `loop`, `while`, `for`, `unsafe`, a block, each with an optional label)
/// starting at `s`.
fn block_end(ts: &[TokenTree], s: usize) -> Option<usize> {
    let k = if is_punct(ts.get(s), '\'') && is_punct(ts.get(s + 2), ':') { s + 3 } else { s };
    let first_brace = |from: usize| -> Option<usize> {
        (from..ts.len()).take_while(|&j| !is_punct(ts.get(j), ';')).find(|&j| brace(ts.get(j)).is_some())
    };
    if brace(ts.get(k)).is_some() {
        return Some(k + 1);
    }
    let TokenTree::Ident(id) = ts.get(k)? else { return None };
    match id.to_string().as_str() {
        "loop" | "unsafe" => brace(ts.get(k + 1)).map(|_| k + 2),
        "match" | "while" | "for" => first_brace(k + 1).map(|g| g + 1),
        "if" => {
            let mut g = first_brace(k + 1)?;
            loop {
                if !is_ident(ts.get(g + 1), "else") {
                    return Some(g + 1);
                }
                if is_ident(ts.get(g + 2), "if") {
                    g = first_brace(g + 3)?;
                } else {
                    return brace(ts.get(g + 2)).map(|_| g + 3);
                }
            }
        },
        _ => None,
    }
}

/// The statements of a block's tokens, as index ranges without their `;`.
fn statements(ts: &[TokenTree]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let (mut s, mut i) = (0, 0);
    while i < ts.len() {
        if i == s {
            if let Some(end) = block_end(ts, s) {
                // `match x { .. }.f()` and `if .. { .. }?` go on to the `;`.
                if !is_punct(ts.get(end), '.') && !is_punct(ts.get(end), '?') {
                    out.push((s, end));
                    i = end + usize::from(is_punct(ts.get(end), ';'));
                    s = i;
                    continue;
                }
                i = end;
                continue;
            }
        }
        if is_punct(ts.get(i), ';') {
            out.push((s, i));
            s = i + 1;
        }
        i += 1;
    }
    if s < ts.len() {
        out.push((s, ts.len()));
    }
    out
}

/// A statement of `block` leaves it: it starts with `return`, `break`,
/// `continue`, `panic!` or `unreachable!`.
fn diverges(block: &Group) -> bool {
    let ts = toks(block.stream());
    statements(&ts).into_iter().any(|(a, b)| {
        let s = ts.get(a..b).unwrap_or_default();
        ["return", "break", "continue"].iter().any(|k| is_ident(s.first(), k))
            || (["panic", "unreachable"].iter().any(|k| is_ident(s.first(), k)) && is_punct(s.get(1), '!'))
    })
}

/// The statement `s` passes only if `check` passed (see the module comment).
fn gate(s: &[TokenTree], check: &str, pass: Pass) -> bool {
    match pass {
        Pass::True => gate_true(s, check),
        Pass::Ok => gate_ok(s, check),
    }
}

/// [`gate`] for a check that returns `bool`.
fn gate_true(s: &[TokenTree], check: &str) -> bool {
    // `if !check(..) || .. { .. return .. } [else ..]`
    if is_ident(s.first(), "if") {
        let Some(g) = s.iter().position(|t| brace(Some(t)).is_some()) else { return false };
        let cond = s.get(1..g).unwrap_or_default();
        let negated = split_op(cond, '|')
            .iter()
            .any(|d| is_punct(d.first(), '!') && is_call(d.get(1..).unwrap_or_default(), check));
        let rest_ok = s.len() == g + 1 || is_ident(s.get(g + 1), "else");
        return negated && rest_ok && brace(s.get(g)).is_some_and(diverges);
    }
    // `assert!(check(..) && ..)`
    if is_ident(s.first(), "assert") && is_punct(s.get(1), '!') && s.len() == 3 {
        let Some(TokenTree::Group(g)) = s.get(2) else { return false };
        let inner = toks(g.stream());
        let cond = inner.split(|t| is_punct(Some(t), ',')).next().unwrap_or_default();
        return split_op(cond, '|').len() == 1 && split_op(cond, '&').iter().any(|c| is_call(c, check));
    }
    false
}

/// [`gate`] for a check that returns a `Result` or an `Option`.
fn gate_ok(s: &[TokenTree], check: &str) -> bool {
    let expr = if is_ident(s.first(), "let") {
        let rest = s.get(1..).unwrap_or_default();
        let Some(eq) = assign(rest) else { return false };
        // `let Some(..) = check(..) else { .. }`
        if let [pat @ .., TokenTree::Ident(e), b] = rest {
            let (pat, expr) = (pat.get(..eq).unwrap_or_default(), pat.get(eq + 1..).unwrap_or_default());
            let some = matches!(pat, [TokenTree::Ident(p), args] if (p == "Some" || p == "Ok") && paren(Some(args)));
            if e == "else" && brace(Some(b)).is_some() {
                return some && is_call(expr, check);
            }
        }
        rest.get(eq + 1..).unwrap_or_default()
    } else {
        s
    };
    // `check(..)?`, through one adapter that keeps failure a failure.
    let [e @ .., q] = expr else { return false };
    if !is_punct(Some(q), '?') {
        return false;
    }
    let adapted = match e {
        [call @ .., dot, TokenTree::Ident(a), args]
            if is_punct(Some(dot), '.')
                && paren(Some(args))
                && ["map_err", "ok_or", "ok_or_else"].iter().any(|n| a == n) =>
        {
            call
        },
        _ => e,
    };
    is_call(e, check) || is_call(adapted, check)
}

/// `ts[at]` is the first block of `if .. check(..) .. { }`.
fn in_if_then(ts: &[TokenTree], at: usize, check: &str) -> bool {
    if brace(ts.get(at)).is_none() {
        return false;
    }
    let stop = |t: &TokenTree| is_punct(Some(t), ';') || is_punct(Some(t), ',') || brace(Some(t)).is_some();
    let head = ts.get(..at).unwrap_or_default();
    let Some(k) = head.iter().rposition(|t| stop(t) || is_ident(Some(t), "if")) else { return false };
    if !is_ident(head.get(k), "if") {
        return false;
    }
    let cond = head.get(k + 1..).unwrap_or_default();
    split_op(cond, '|').len() == 1 && split_op(cond, '&').iter().any(|c| is_call(c, check))
}

/// Not a block, and no gate counts inside: a macro's arguments
/// (`name!(..)`, `name! { .. }`).
fn is_macro(ts: &[TokenTree], at: usize) -> bool {
    const KEYWORDS: &[&str] = &["if", "while", "match", "return", "in", "let", "else", "break", "await", "mut"];
    let name = at.checked_sub(2).and_then(|k| ts.get(k));
    is_punct(at.checked_sub(1).and_then(|k| ts.get(k)), '!')
        && matches!(name, Some(TokenTree::Ident(i)) if !KEYWORDS.iter().any(|k| i == k))
}

/// One level on the way from a function's body to a site.
struct Frame {
    toks: Toks,
    /// The index of the token that holds the site.
    at: usize,
    /// A block: a brace group outside a macro's arguments.
    block: bool,
    /// In a macro's arguments.
    in_macro: bool,
}

/// A gate at some level dominates the site.
fn guarded(frames: &[Frame], check: &str, pass: Pass) -> bool {
    frames.iter().filter(|f| !f.in_macro).any(|f| {
        (pass == Pass::True && in_if_then(&f.toks, f.at, check))
            || (f.block
                && statements(&f.toks)
                    .into_iter()
                    .take_while(|(_, b)| *b <= f.at)
                    .any(|(a, b)| gate(f.toks.get(a..b).unwrap_or_default(), check, pass)))
    })
}

/// The indices of the bodies of the functions defined in `ts`.
fn nested_bodies(ts: &[TokenTree]) -> Vec<usize> {
    let mut out = Vec::new();
    for (i, t) in ts.iter().enumerate() {
        if is_ident(Some(t), "fn") && matches!(ts.get(i + 1), Some(TokenTree::Ident(_))) {
            let after = (i + 2..ts.len()).take_while(|&j| !is_punct(ts.get(j), ';'));
            out.extend(after.into_iter().find(|&j| brace(ts.get(j)).is_some()));
        }
    }
    out
}

struct Want<'a> {
    check: &'a str,
    pass: Pass,
    callee: &'a str,
    lines: Option<&'a [usize]>,
}

/// Each site under the top frame: its line, and whether it is guarded.
fn walk(frames: &mut Vec<Frame>, want: &Want, out: &mut Vec<(usize, bool)>) {
    let Some(top) = frames.last() else { return };
    let skip = nested_bodies(&top.toks);
    for i in 0..top.toks.len() {
        let Some((t, before)) =
            frames.last().and_then(|f| Some((f.toks.get(i)?.clone(), f.toks.get(i.wrapping_sub(1)).cloned())))
        else {
            break;
        };
        let at_line = |l: usize| want.lines.is_none_or(|ls| ls.contains(&l));
        match &t {
            TokenTree::Ident(id) if id == want.callee && at_line(line(&t)) && !is_ident(before.as_ref(), "fn") => {
                if let Some(f) = frames.last_mut() {
                    f.at = i;
                }
                out.push((line(&t), guarded(frames, want.check, want.pass)));
            },
            TokenTree::Group(g) if !skip.contains(&i) => {
                let mac = frames.last().is_some_and(|f| f.in_macro || is_macro(&f.toks, i));
                if let Some(f) = frames.last_mut() {
                    f.at = i;
                }
                let block = g.delimiter() == Delimiter::Brace && !mac;
                frames.push(Frame { toks: toks(g.stream()), at: 0, block, in_macro: mac });
                walk(frames, want, out);
                frames.pop();
            },
            _ => {},
        }
    }
}

/// The bodies of the functions named `name` in `ts`, at any depth.
fn bodies(ts: &[TokenTree], name: &str, out: &mut Vec<Group>) {
    for (i, t) in ts.iter().enumerate() {
        if is_ident(Some(t), "fn") && is_ident(ts.get(i + 1), name) {
            let after = ts.get(i + 2..).unwrap_or_default().iter().take_while(|t| !is_punct(Some(t), ';'));
            out.extend(after.into_iter().find_map(|t| brace(Some(t))).cloned());
        }
        if let TokenTree::Group(g) = t {
            bodies(&toks(g.stream()), name, out);
        }
    }
}

/// Why `check`, which passes as `pass` says, does not guard each use of
/// `callee` (the last segment of a path) in the function `func` of the
/// source `src`. With `lines`, the uses on those lines count, each line
/// must have one, and the function is the innermost one named `func` that
/// holds them; without, every use counts, there must be one, and `func`
/// must name one function.
pub fn gate_errors(
    src: &str,
    func: &str,
    (check, pass): (&str, Pass),
    callee: &str,
    lines: Option<&[usize]>,
) -> Vec<String> {
    let ts = match src.parse::<TokenStream>() {
        Ok(ts) => toks(ts),
        Err(e) => return vec![format!("cannot read the source: {e:?}")],
    };
    let mut found = Vec::new();
    bodies(&ts, func, &mut found);
    let holds = |g: &Group| {
        let (a, b) = (g.span().start().line, g.span().end().line);
        lines.is_some_and(|ls| ls.iter().all(|l| a <= *l && *l <= b))
    };
    let body = match lines {
        Some(_) => found.iter().filter(|g| holds(g)).max_by_key(|g| g.span().start().line),
        None if found.len() == 1 => found.first(),
        None => return vec![format!("`{func}` names {} functions in the file; it must name one", found.len())],
    };
    let Some(body) = body else { return vec![format!("no function `{func}` holds the call")] };
    let mut frames = vec![Frame { toks: toks(body.stream()), at: 0, block: true, in_macro: false }];
    let mut sites = Vec::new();
    walk(&mut frames, &Want { check, pass, callee, lines }, &mut sites);
    let mut errs = Vec::new();
    match lines {
        Some(ls) => {
            for l in ls.iter().filter(|l| !sites.iter().any(|(s, _)| s == *l)) {
                errs.push(format!("line {l} has no `{callee}`, so the rule cannot find the call"));
            }
        },
        None if sites.is_empty() => errs.push(format!("`{func}` has no `{callee}`")),
        None => {},
    }
    let how = match pass {
        Pass::True => format!("`if !{check}(..) {{ return .. }}`, or put it in `if {check}(..) {{ .. }}`"),
        Pass::Ok => format!("`{check}(..)?` or `let Some(..) = {check}(..) else {{ return .. }}`"),
    };
    for (l, _) in sites.iter().filter(|(_, ok)| !ok) {
        errs.push(format!(
            "`{callee}` at line {l} can run before `{check}` passes; in `{func}`, before it, call {how}"
        ));
    }
    errs
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The errors of `check` guarding `call` in `f` of `body` (a function),
    /// with `fits` returning `bool` and `ok` a `Result` or an `Option`.
    fn errs(body: &str) -> Vec<String> {
        let src = format!("fn f(x: u8) -> Result<u8, E> {{\n{body}\n}}\n");
        let pass = if body.contains("fits") { ("fits", Pass::True) } else { ("ok", Pass::Ok) };
        gate_errors(&src, "f", pass, "call", None)
    }

    #[test]
    fn gates_that_guard() {
        for ok in [
            "if !fits(x) { return Err(E); } call(x)",
            "if !self.keys.fits(&x) { log(); return Err(E); } let g = |y| call(y); g(x)",
            "if !fits(x) || x > 9 { panic!(\"no\"); } else { other(); } call(x)",
            "if !fits(x) { unreachable!() } loop { call(x); }",
            "for y in 0..x { if !m::fits(y) { continue; } call(y); }",
            "let Some(v) = ok(x) else { return Err(E) }; call(v)",
            "ok(x)?; call(x)",
            "let v = Pool::ok(x).map_err(E::from)?; call(v)",
            "assert!(x > 0 && fits(x), \"x {x}\"); call(x)",
            "if x > 0 && fits(x) { call(x) } else { 0 }",
            "if a { 0 } else if fits(x) { call(x) } else { 1 }",
            "if !fits(x) { return Err(E); } match x { 0 => call(x), _ => { let y = vec![call(x)]; y } }",
            "'a: { if !fits(x) { break 'a; } call(x); }",
        ] {
            assert_eq!(errs(ok), Vec::<String>::new(), "{ok}");
        }
    }

    #[test]
    fn shapes_that_do_not_guard() {
        for bad in [
            // Nothing, or the check after the call.
            "call(x)",
            "call(x); if !fits(x) { return Err(E); }",
            // A gate that does not leave, or leaves only sometimes.
            "if !fits(x) { log(); } call(x)",
            "if !fits(x) { if y { return Err(E); } } call(x)",
            "if !fits(x) && y { return Err(E); } call(x)",
            // A gate in another block, or in the same statement as the call.
            "if y { if !fits(x) { return Err(E); } } call(x)",
            "if !fits(x) || call(x) { return Err(E); }",
            "if fits(x) { a() } else { call(x) }",
            "if fits(x) || y { call(x) }",
            "while fits(x) { call(x); }",
            // A gate in a closure, a macro or a nested function.
            "let g = || { if !fits(x) { return; } }; call(x)",
            "m! { if !fits(x) { return; } }; call(x)",
            "fn g() { if !fits(1) { return; } } call(x)",
            // Shapes the rule does not read.
            "if !(fits(x)) { return Err(E); } call(x)",
            "if !fits(x).ok() { return Err(E); } call(x)",
            "if !a().fits(x) { return Err(E); } call(x)",
            "let None = ok(x) else { return Err(E) }; call(x)",
            "ok(x).unwrap_or(Ok(()))?; call(x)",
            "let g = |y| ok(y)?; call(x)",
            "debug_assert!(fits(x)); call(x)",
            "assert!(fits(x) || y); call(x)",
            // Only a passed check reaches the gate's own `else` branch, but the
            // rule does not read it.
            "if !fits(x) { return Err(E); } else { call(x) }",
        ] {
            assert!(!errs(bad).is_empty(), "{bad}");
        }
        // A gate of the other kind: `?` on a `bool` check means nothing.
        let src = "fn f(x: u8) {\n    fits(x)?;\n    if !ok(x) { return; }\n    call(x);\n}\n";
        assert!(!gate_errors(src, "f", ("fits", Pass::True), "call", None).is_empty());
        assert!(!gate_errors(src, "f", ("ok", Pass::Ok), "call", None).is_empty());
    }

    #[test]
    fn every_use_counts_and_lines_pick_the_call() {
        let src = "fn f(x: u8) {\n    if !fits(x) { return; }\n    call(x);\n}\nfn g(x: u8) {\n    call(x);\n}\n";
        let fits = ("fits", Pass::True);
        assert!(gate_errors(src, "f", fits, "call", Some(&[3])).is_empty());
        let e = gate_errors(src, "g", fits, "call", Some(&[6]));
        assert!(e.len() == 1 && e[0].contains("`call` at line 6 can run before `fits` passes"), "{e:?}");
        let e = gate_errors(src, "f", fits, "call", Some(&[2]));
        assert!(e.len() == 1 && e[0].contains("line 2 has no `call`"), "{e:?}");
        assert_eq!(gate_errors(src, "f", fits, "call", Some(&[9])), vec!["no function `f` holds the call"]);
        let e = gate_errors(src, "f", fits, "other", Some(&[3]));
        assert!(e.len() == 1 && e[0].contains("line 3 has no `other`"), "{e:?}");
        assert!(gate_errors(src, "f", fits, "call", None).is_empty());
        assert!(gate_errors(src, "f", fits, "other", None)[0].contains("`f` has no `other`"));
        let twice = format!("{src}mod m {{ fn f() {{}} }}\n");
        assert!(gate_errors(&twice, "f", fits, "call", None)[0].contains("names 2 functions"));
        // A second use, later and not guarded, fails.
        let two = "fn f(x: u8) {\n    if y { if !fits(x) { return; } call(x); }\n    call(x);\n}\n";
        let e = gate_errors(two, "f", fits, "call", None);
        assert!(e.len() == 1 && e[0].contains("line 3"), "{e:?}");
    }

    #[test]
    fn splits_statements() {
        let ts =
            toks("let a = 1; if x { } else if y { } else { } match z { } .f(); loop { } 'l: { } a".parse().unwrap());
        let got: Vec<(usize, usize)> = statements(&ts);
        let text = |(a, b): (usize, usize)| ts[a..b].iter().map(ToString::to_string).collect::<Vec<_>>().join(" ");
        let got: Vec<String> = got.into_iter().map(text).collect();
        assert_eq!(
            got,
            vec!["let a = 1", "if x { } else if y { } else { }", "match z { } . f ()", "loop { }", "' l : { }", "a"]
        );
    }
}
