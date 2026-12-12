//! Validate required values while replay still holds the decoded batch.
use super::*;

verus! {

pub open spec fn present(row: Seq<Val>, cols: Seq<ColDefV>) -> bool {
    &&& row.len() == cols.len()
    &&& forall|j: int| 0 <= j < cols.len() && (#[trigger] cols[j]).2 ==> row[j] != Val::Null
}

fn row_present(row: &[Value], cols: &[ColDef]) -> (ok: bool)
    ensures ok == present(row.deep_view(), cols.deep_view()),
{
    if row.len() != cols.len() { return false; }
    let mut i = 0;
    while i < cols.len()
        invariant
            i <= cols.len() == row.len(),
            forall|j: int| 0 <= j < i && (#[trigger] cols.deep_view()[j]).2 ==> row.deep_view()[j] != Val::Null,
        decreases cols.len() - i,
    {
        assert(cols.deep_view()[i as int] == cols@[i as int]@);
        assert(row.deep_view()[i as int] == row@[i as int]@);
        if cols[i].not_null && matches!(row[i], Value::Null) {
            assert(!present(row.deep_view(), cols.deep_view()));
            return false;
        }
        i += 1;
    }
    true
}

/// Check every put, including a key overwritten later in the same batch.
/// Deletes have no values. No row or index page needs to be fetched.
pub fn writes_present(def: &TableDef, ops: &[KeyOp]) -> (ok: bool)
    ensures ok == (forall|i: int| 0 <= i < ops.len() ==>
        ((#[trigger] ops_view(ops@)[i]).1 matches Some(row) ==> present(row, def@.2))),
{
    let mut i = 0;
    while i < ops.len()
        invariant
            i <= ops.len(),
            forall|j: int| 0 <= j < i ==>
                ((#[trigger] ops_view(ops@)[j]).1 matches Some(row) ==> present(row, def@.2)),
        decreases ops.len() - i,
    {
        assert(ops_view(ops@)[i as int] == ops@[i as int]@);
        if let Some(row) = &ops[i].row {
            if !row_present(row, &def.cols) {
                assert(!present(ops_view(ops@)[i as int].1->Some_0, def@.2));
                return false;
            }
        }
        i += 1;
    }
    true
}

}
