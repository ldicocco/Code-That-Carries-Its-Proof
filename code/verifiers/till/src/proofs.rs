//! What Kani checks. An ordinary build does not see this file.

use super::{naive_into, split_into};

// ANCHOR: check
/// The largest table that we look at.
const MOST: usize = 4;

fn check(split: fn(u32, &mut [u32])) {
    let total: u32 = kani::any();
    let guests: usize = kani::any();
    kani::assume(0 < guests && guests <= MOST);
    let mut room = [0; MOST];
    let shares = &mut room[..guests];

    split(total, shares);

    let sum: u64 = shares.iter().map(|&share| u64::from(share)).sum();
    assert!(sum == u64::from(total), "no cent is lost");
    let (least, most) = (shares.iter().min(), shares.iter().max());
    let close = least
        .zip(most)
        .is_some_and(|(least, most)| most - least <= 1);
    assert!(close, "no two shares differ by more than one cent");
}
// ANCHOR_END: check

// ANCHOR: harness
#[kani::proof]
#[kani::unwind(5)]
fn split_into_is_fair() {
    check(split_into);
}

#[kani::proof]
#[kani::unwind(5)]
fn naive_into_is_fair() {
    check(naive_into);
}
// ANCHOR_END: harness

// ANCHOR: short
/// The same with too small a bound for the loops.
#[kani::proof]
#[kani::unwind(4)]
fn bound_too_small() {
    check(split_into);
}
// ANCHOR_END: short

// ANCHOR: any_length
/// No table is empty, says the caller. Nobody has said how large it may be.
#[kani::proof]
#[kani::unwind(2)]
fn how_many_guests() {
    let length: usize = kani::any();
    kani::assume(0 < length);
    assert!(0 < length as u32, "there is somebody to divide by");
}
// ANCHOR_END: any_length
