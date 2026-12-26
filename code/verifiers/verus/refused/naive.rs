//! Chapter 17: the splitter that forgets the remainder. Verus refuses it.

use vstd::prelude::*;

verus! {

pub open spec fn sum(shares: Seq<u32>) -> int
    decreases shares.len(),
{
    if shares.len() == 0 { 0 } else { sum(shares.drop_last()) + shares.last() }
}

// ANCHOR: naive
pub fn naive_into(total: u32, shares: &mut [u32])
    requires
        0 < old(shares)@.len() <= u32::MAX,
    ensures
        sum(final(shares)@) == total,
{
    let share = total / shares.len() as u32;
    let mut i = 0;
    while i < shares.len()
        invariant
            i <= shares@.len(),
            sum(shares@.take(i as int)) == i * share,
        decreases shares@.len() - i,
    {
        let ghost before = shares@.take(i as int);
        shares[i] = share;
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
// ANCHOR_END: naive

} // verus!

fn main() {}
