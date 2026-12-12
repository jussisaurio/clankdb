use super::*;
use clank_spec::Value::{self, Int, Null};

fn pair(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Binary(op, Box::new(a), Box::new(b))
}

#[test]
fn check_aliases_not_just_permutations() {
    // FROM widths 2,1,0,2. Move the last two aliases in front.
    let src = [0, 2, 3, 3, 5];
    let dst = [0, 0, 2, 4, 5];
    let order = [2, 3, 0, 1];
    let map = [2, 3, 4, 0, 1];
    let back = [3, 4, 0, 1, 2];
    assert!(check_layout(&src, &dst, &order, &order, &map, &back));
    // Both directions are inverses, but two columns within one alias moved.
    assert!(!check_layout(&src, &dst, &order, &order, &[3, 2, 4, 0, 1], &[3, 4, 1, 0, 2]));
    // Replacing a zero-width occurrence does not change any row bytes.
    assert!(!check_layout(&src, &dst, &[3, 3, 0, 1], &order, &map, &back));
    assert!(!check_layout(&src, &[0, 0, 2, 3, 5], &order, &order, &map, &back));
    assert!(!check_layout(&src, &dst, &order, &order, &map, &map));
    assert!(!check_layout(&src, &dst, &order, &order, &[usize::MAX, 3, 4, 0, 1], &back));
    assert!(!check_layout(&[0, 2, usize::MAX, 3, 5], &dst, &order, &order, &map, &back));
    assert!(!check_layout(&[], &[], &[], &[], &[], &[]));
    assert!(check_layout(&[0], &[0], &[], &[], &[], &[]));
}

#[test]
fn remap_keeps_nulls_and_first_error() {
    use BinOp::*;
    use Expr::{Col, Lit, Unary};
    let map = [2, 3, 4, 0, 1];
    let eq = pair(Eq, Col(3), Col(1));
    let zero = pair(Div, Col(0), Col(4));
    let overflow = pair(Add, Col(0), Lit(Int(i64::MAX)));
    let exprs = [
        eq.clone(),
        Unary(UnOp::IsNotNull, Box::new(Col(2))),
        pair(And, eq.clone(), zero.clone()),
        pair(Or, zero.clone(), eq),
        pair(Add, overflow.clone(), zero.clone()),
        pair(Add, zero, overflow),
    ];
    for x in [Null, Int(2), Int(0), Value::Text(vec![])] {
        let a = [Int(1), Int(2), Null, x.clone(), Int(0)];
        let b = [x, Int(0), Int(1), Int(2), Null];
        let transformed = exprs.iter().map(|e| remap(e, &map).unwrap()).collect::<Vec<_>>();
        assert_eq!(transformed.len(), exprs.len());
        for (e, out) in exprs.iter().zip(&transformed) {
            assert_eq!(eval_row(e, &a), eval_row(out, &b));
        }
    }
    assert!(remap(&Col(5), &map).is_none());
    assert!(remap(&pair(And, Lit(Value::Bool(false)), Col(5)), &map).is_none());
}

fn permutations(order: &mut [usize], i: usize, visit: &impl Fn(&[usize])) {
    if i == order.len() {
        visit(order);
        return;
    }
    for j in i..order.len() {
        order.swap(i, j);
        permutations(order, i + 1, visit);
        order.swap(i, j);
    }
}

fn inverse(order: &[usize]) -> Vec<usize> {
    let mut out = vec![0; order.len()];
    for (i, &j) in order.iter().enumerate() {
        out[j] = i;
    }
    out
}

#[test]
fn all_orders_only_accept_the_concatenated_alias_columns() {
    let src = [0, 2, 3, 3, 5];
    permutations(&mut [0, 1, 2, 3], 0, &|order| {
        let mut expected = Vec::new();
        let mut dst = vec![0];
        for &i in order {
            expected.extend(src[i]..src[i + 1]);
            dst.push(expected.len());
        }
        let to = inverse(order);
        permutations(&mut [0, 1, 2, 3, 4], 0, &|back| {
            assert_eq!(check_layout(&src, &dst, order, &to, &inverse(back), back), back == expected);
        });
    });
}

#[test]
fn checked_predicates_preserve_each_clause_across_every_order() {
    use BinOp::{And, Eq, Lt};
    use ColType::{Int as I, Text as T};
    use Expr::{Col, Lit, Unary};
    let src = [0, 2, 3, 3, 5];
    let types = [I, T, I, T, I];
    let first = pair(Eq, Col(2), Col(0));
    let second = pair(And, pair(Eq, Col(1), Col(3)), pair(Lt, Col(4), Col(0)));
    let filter = pair(And, first.clone(), Unary(UnOp::IsNull, Box::new(Col(3))));
    let ons = [None, Some(first.clone()), None, Some(second.clone())];
    let pred = Some(filter.clone());
    let original = [first, second, filter];
    permutations(&mut [0, 1, 2, 3], 0, &|order| {
        let got = checked_predicates(&ons, &pred, &types, &src, order).unwrap();
        assert_eq!(got.len(), original.len());
        let mut moved = Vec::new();
        for &i in order {
            moved.extend(src[i]..src[i + 1]);
        }
        let target: Vec<_> = moved.iter().map(|&j| types[j]).collect();
        for e in &got {
            assert!(pred_total(e, &target));
        }
        for v in [Null, Value::Text(vec![1]), Value::Text(vec![2])] {
            for id in [Null, Int(0), Int(2)] {
                let input = [Int(2), Value::Text(vec![1]), id, v.clone(), Int(1)];
                let row: Vec<_> = moved.iter().map(|&j| input[j].clone()).collect();
                for (e, x) in original.iter().zip(&got) {
                    assert_eq!(eval_row(e, &input), eval_row(x, &row));
                }
            }
        }
        assert!(checked_predicates(&[None, None, None, None], &Some(Lit(Null)), &types, &src, order).is_some());
        assert!(checked_predicates(&[None, None, None, None], &None, &types, &src, order).unwrap().is_empty());
    });
}

#[test]
fn checked_predicates_reject_bad_prefix_layout_or_type() {
    use BinOp::{Div, Eq};
    use Expr::{Col, Lit};
    let types = [ColType::Int; 3];
    let offsets = [0, 1, 2, 3];
    let order = [2, 0, 1];
    let early = pair(Eq, Col(1), Col(2));
    let none = [None, None, None];
    let reject = |ons: &[Option<Expr>], pred: &Option<Expr>, src: &[usize], aliases: &[usize]| {
        assert!(checked_predicates(ons, pred, &types, src, aliases).is_none());
    };
    // Valid only once the third alias is visible.
    assert!(checked_predicates(&none, &Some(early.clone()), &types, &offsets, &order).is_some());
    reject(&[None, Some(early), None], &None, &offsets, &order);
    reject(&[Some(Lit(Null)), None, None], &None, &offsets, &order);
    reject(&none, &Some(pair(Eq, Col(2), Lit(Value::Text(vec![])))), &offsets, &order);
    reject(&none, &Some(pair(Eq, Col(2), pair(Div, Col(1), Lit(Int(0))))), &offsets, &order);
    reject(&none, &None, &offsets, &[2, 0, 0]);
    reject(&none, &None, &offsets, &[2, 0, usize::MAX]);
    reject(&none, &None, &[0, 2, 1, 3], &order);
    reject(&none, &None, &[0, 2, 3, usize::MAX], &order);
    reject(&none, &None, &[0, 1, 2], &order);
    reject(&none[..2], &None, &offsets, &order);
}
