//! Chapter 17: the bill, split in place, with a statement and the hints that Verus needs.

use vstd::prelude::*;

verus! {

// ANCHOR: spec
/// What was collected, in cents. An `int` has no largest value.
pub open spec fn sum(shares: Seq<u32>) -> int
    decreases shares.len(),
{
    if shares.len() == 0 { 0 } else { sum(shares.drop_last()) + shares.last() }
}

pub open spec fn fair(total: u32, shares: Seq<u32>) -> bool {
    &&& sum(shares) == total
    &&& forall|i: int, j: int|
        0 <= i < shares.len() && 0 <= j < shares.len() ==> shares[i] <= shares[j] + 1
}
// ANCHOR_END: spec

// ANCHOR: contract
/// Splits a bill, one share for each place. The first places pay one cent more.
pub fn split_into(total: u32, shares: &mut [u32])
    requires
        0 < old(shares)@.len() <= u32::MAX,
    ensures
        final(shares)@.len() == old(shares)@.len(),
        fair(total, final(shares)@),
// ANCHOR_END: contract
// ANCHOR: body
{
    let guests = shares.len() as u32;
    let share = total / guests;
    let extra = total % guests;
    proof {
        assert(total == guests * share + extra) by (nonlinear_arith)
            requires guests > 0, share == total / guests, extra == total % guests;
        // A cent is left over only if there are two guests or more.
        assert(extra > 0 ==> share < u32::MAX) by (nonlinear_arith)
            requires total == guests * share + extra, extra < guests;
    }
    let mut i = 0;
    while i < shares.len()
        invariant
            i <= shares@.len() == guests,
            extra < guests,
            total == guests * share + extra,
            extra > 0 ==> share < u32::MAX,
            forall|k: int| 0 <= k < i ==>
                shares@[k] == share + if k < extra { 1int } else { 0 },
            sum(shares@.take(i as int))
                == i * share + if i < extra { i as int } else { extra as int },
        decreases shares@.len() - i,
    {
        let ghost before = shares@.take(i as int);
        shares[i] = if (i as u32) < extra { share + 1 } else { share };
        proof {
            assert(shares@.take(i + 1).drop_last() =~= before);
            assert((i + 1) * share == i * share + share) by (nonlinear_arith);
        }
        i += 1;
    }
    proof {
        assert(shares@.take(shares@.len() as int) =~= shares@);
    }
}
// ANCHOR_END: body

} // verus!

fn main() {}
