//! Chapter 22: what a guest pays after a discount, before and after an afternoon with Kani.

#[cfg(kani)]
mod proofs;

// ANCHOR: before
/// What a guest pays after a discount, in cents. The discount is rounded down.
pub fn after_discount_before(price: u32, percent: u32) -> u32 {
    price - price * percent / 100
}
// ANCHOR_END: before

// ANCHOR: after
/// What a guest pays after a discount, in cents. The discount is rounded down.
pub fn after_discount(price: u32, percent: u32) -> u32 {
    let discount = u64::from(price) * u64::from(percent) / 100;
    price.saturating_sub(u32::try_from(discount).unwrap_or(u32::MAX))
}
// ANCHOR_END: after
