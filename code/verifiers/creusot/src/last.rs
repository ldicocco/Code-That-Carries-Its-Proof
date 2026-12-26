//! Chapter 17: a function that lends a part of what was lent to it.

use creusot_std::prelude::*;

// ANCHOR: last
/// Lends the last guest's share, so that the caller may change it.
#[requires(0 < shares@.len())]
#[ensures(*result == shares@[shares@.len() - 1])]
#[ensures((^shares)@.len() == shares@.len())]
#[ensures((^shares)@[shares@.len() - 1] == ^result)]
#[ensures(forall<k> 0 <= k && k < shares@.len() - 1 ==> (^shares)@[k] == shares@[k])]
pub fn last(shares: &mut [u32]) -> &mut u32 {
    let end = shares.len() - 1;
    &mut shares[end]
}

/// The last guest pays the tip as well.
#[requires(0 < shares@.len() && shares@[shares@.len() - 1]@ + tip@ <= u32::MAX@)]
#[ensures((^shares)@[shares@.len() - 1]@ == shares@[shares@.len() - 1]@ + tip@)]
pub fn add_tip(tip: u32, shares: &mut [u32]) {
    *last(shares) += tip;
}
// ANCHOR_END: last
