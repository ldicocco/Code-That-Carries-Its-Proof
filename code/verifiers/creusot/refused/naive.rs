//! Chapter 17: the splitter that forgets the remainder. Creusot refuses it.

use creusot_std::prelude::*;

#[logic(open)]
#[variant(n)]
#[requires(0 <= n && n <= shares.len())]
pub fn sum_to(shares: Seq<u32>, n: Int) -> Int {
    pearlite! { if n == 0 { 0 } else { sum_to(shares, n - 1) + shares[n - 1]@ } }
}

#[logic]
#[variant(n)]
#[requires(0 <= n && n <= before.len() && n <= after.len())]
#[requires(forall<k> 0 <= k && k < n ==> before[k] == after[k])]
#[ensures(sum_to(before, n) == sum_to(after, n))]
fn same_start(before: Seq<u32>, after: Seq<u32>, n: Int) {
    if n > 0 {
        same_start(before, after, n - 1)
    }
}

// ANCHOR: naive
#[requires(0 < shares@.len() && shares@.len() <= u32::MAX@)]
#[ensures(sum_to((^shares)@, (^shares)@.len()) == total@)]
pub fn naive_into(total: u32, shares: &mut [u32]) {
    let share = total / shares.len() as u32;
    let mut i = 0;
    #[variant(shares@.len() - i@)]
    #[invariant(i@ <= shares@.len())]
    #[invariant(sum_to(shares@, i@) == i@ * share@)]
    while i < shares.len() {
        let before = snapshot! { shares@ };
        shares[i] = share;
        proof_assert! { same_start(*before, shares@, i@); true };
        i += 1;
    }
}
// ANCHOR_END: naive
