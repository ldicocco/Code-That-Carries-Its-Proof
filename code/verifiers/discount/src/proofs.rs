//! What a discount promises, for every price and every percentage up to 100.
use crate::{after_discount, after_discount_before};

// ANCHOR: harness
/// The discount is `percent` of the price, less a part of a cent.
fn check(after_discount: fn(u32, u32) -> u32) {
    let price: u32 = kani::any();
    let percent: u32 = kani::any();
    kani::assume(percent <= 100);

    let pays = after_discount(price, percent);

    assert!(pays <= price, "a discount makes nothing dearer");
    let given = u64::from(price - pays) * 100;
    let promised = u64::from(price) * u64::from(percent);
    assert!(given <= promised, "nobody gets more than was promised");
    assert!(promised < given + 100, "nobody loses a whole cent");
}

#[kani::proof]
fn before() {
    check(after_discount_before);
}

#[kani::proof]
fn after() {
    check(after_discount);
}
// ANCHOR_END: harness
