//! Chapter 17: the bill of Chapter 1, split in place.

#[cfg(kani)]
mod proofs;

// ANCHOR: split_into
/// Splits a bill, one share for each place. The first places pay one cent more.
pub fn split_into(total: u32, shares: &mut [u32]) {
    let guests = shares.len() as u32;
    let share = total / guests;
    let extra = total % guests;
    let mut i = 0;
    while i < shares.len() {
        shares[i] = if (i as u32) < extra { share + 1 } else { share };
        i += 1;
    }
}
// ANCHOR_END: split_into

// ANCHOR: naive_into
/// Divides and forgets the remainder.
pub fn naive_into(total: u32, shares: &mut [u32]) {
    let guests = shares.len() as u32;
    shares.fill(total / guests);
}
// ANCHOR_END: naive_into

// ANCHOR: last
/// Lends the last guest's share, so that the caller may change it.
pub fn last(shares: &mut [u32]) -> &mut u32 {
    let end = shares.len() - 1;
    &mut shares[end]
}

/// The last guest pays the tip as well.
pub fn add_tip(tip: u32, shares: &mut [u32]) {
    *last(shares) += tip;
}
// ANCHOR_END: last
