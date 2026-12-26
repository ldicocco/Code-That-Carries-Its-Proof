// harness: run
//! Chapter 8: one sum that does not fit, and five things that Rust can do about it.
//!
//! Run with: `cargo run --example ch08_four_sums`

use std::panic;

// ANCHOR: sums
fn main() {
    let (food, drinks) = (200_u8, 100_u8);
    println!("wrapping:    {}", food.wrapping_add(drinks));
    println!("overflowing: {:?}", food.overflowing_add(drinks));
    println!("saturating:  {}", food.saturating_add(drinks));
    println!("checked:     {:?}", food.checked_add(drinks));

    panic::set_hook(Box::new(|_| {}));
    let sum = panic::catch_unwind(|| food + drinks);
    let answer = if sum.is_ok() { "a number" } else { "a panic" };
    println!("plain:       {answer}");
}
// ANCHOR_END: sums
