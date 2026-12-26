// harness: run
//! Chapter 19: in Rust, a constant's name in a pattern is the constant.

// ANCHOR: limit
/// The most that one guest may owe, in cents.
const LIMIT: u32 = 50_000;

fn is_the_limit(owed: Option<u32>) -> bool {
    matches!(owed, Some(LIMIT))
}

fn main() {
    println!("{}", is_the_limit(Some(7)));
    println!("{}", is_the_limit(Some(50_000)));
}
// ANCHOR_END: limit
