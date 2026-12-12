use clank_spec::{key_split::split_key, ColType, KeyCol, KeyDef, Value};

#[test]
fn encoded_prefix_is_independent_of_suffix() {
    for flags in 0..16 {
        let text = KeyCol { ty: ColType::Text, desc: flags & 1 != 0, nullable: flags & 2 != 0 };
        let int = KeyCol { ty: ColType::Int, desc: flags & 4 != 0, nullable: flags & 8 != 0 };
        let def = KeyDef { cols: vec![text, int], idx: vec![1, 0] };
        for s in [Value::Null, Value::Text(vec![]), Value::Text((0..=255).collect())] {
            for i in [Value::Null, Value::Int(i64::MIN), Value::Int(i64::MAX)] {
                let Some(key) = def.key_of(&[i.clone(), s.clone()]) else { continue };
                let mut bytes = key.to_bytes();
                let n = bytes.len();
                for cut in 0..n {
                    assert_eq!(split_key(&def.cols, &bytes[..cut]), None);
                }
                for b in [0, 255, 1, 254, 0, 0] {
                    bytes.push(b);
                    assert_eq!(split_key(&def.cols, &bytes), Some((n, i == Value::Null || s == Value::Null)));
                }
            }
        }
        let z = if text.desc { 255 } else { 0 };
        let mut bad = vec![];
        if text.nullable {
            assert_eq!(split_key(&[text], &[7, z, z]), None);
            bad.push(z ^ 1);
        }
        bad.extend([z, 7, z, z]);
        assert_eq!(split_key(&[text], &bad), None);
    }
}
