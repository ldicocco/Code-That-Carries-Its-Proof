//! Chapter 17: the bill, split in place, with a statement and the hints that Creusot needs.

use creusot_std::prelude::*;

pub mod last;

// ANCHOR: spec
/// What the first `n` guests pay, in cents. An `Int` has no largest value.
#[logic(open)]
#[variant(n)]
#[requires(0 <= n && n <= shares.len())]
pub fn sum_to(shares: Seq<u32>, n: Int) -> Int {
    pearlite! { if n == 0 { 0 } else { sum_to(shares, n - 1) + shares[n - 1]@ } }
}

#[logic(open)]
pub fn fair(total: u32, shares: Seq<u32>) -> bool {
    pearlite! {
        sum_to(shares, shares.len()) == total@
            && forall<i, j> 0 <= i && i < shares.len() && 0 <= j && j < shares.len()
                ==> shares[i]@ <= shares[j]@ + 1
    }
}
// ANCHOR_END: spec

// ANCHOR: lemma
/// Places from `n` on have no part in the sum of the first `n`.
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
// ANCHOR_END: lemma

// ANCHOR: contract
/// Splits a bill, one share for each place. The first places pay one cent more.
#[requires(0 < shares@.len() && shares@.len() <= u32::MAX@)]
#[ensures((^shares)@.len() == shares@.len())]
#[ensures(fair(total, (^shares)@))]
pub fn split_into(total: u32, shares: &mut [u32]) {
    // ANCHOR_END: contract
    // ANCHOR: body
    let guests = shares.len() as u32;
    let share = total / guests;
    let extra = total % guests;
    let mut i = 0;
    #[variant(shares@.len() - i@)]
    #[invariant(i@ <= shares@.len() && shares@.len() == guests@)]
    #[invariant(forall<k> 0 <= k && k < i@ ==>
        shares@[k]@ == share@ + if k < extra@ { 1 } else { 0 })]
    #[invariant(sum_to(shares@, i@) == i@ * share@ + if i@ < extra@ { i@ } else { extra@ })]
    while i < shares.len() {
        let before = snapshot! { shares@ };
        shares[i] = if (i as u32) < extra { share + 1 } else { share };
        proof_assert! { same_start(*before, shares@, i@); true };
        i += 1;
    }
    // ANCHOR_END: body
}
