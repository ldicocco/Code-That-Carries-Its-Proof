// harness: run
//! Lengths in types: what const generics can say, and how a length that is only known at
//! run time gets into a type.
//!
//! Run with: `cargo run --example ch05_arrays`

// ANCHOR: deal
/// One share for each guest. The two arrays have the same length, or this is no call.
fn deal<const N: usize>(guests: [&str; N], shares: [u32; N]) -> [(&str, u32); N] {
    std::array::from_fn(|i| (guests[i], shares[i]))
}
// ANCHOR_END: deal

// ANCHOR: at_run_time
/// The length of a slice is a number at run time. `try_into` compares it, once, and from
/// then on it is in the type.
fn table_of_three(guests: &[&'static str]) -> Option<[&'static str; 3]> {
    guests.try_into().ok()
}
// ANCHOR_END: at_run_time

fn main() {
    println!("{:?}", deal(["Ada", "Kurt", "Per"], [334, 333, 333]));
    println!("{:?}", table_of_three(&["Ada", "Kurt", "Per"]));
    println!("{:?}", table_of_three(&["Ada", "Kurt"]));
    println!(
        "&[u32; 3] takes {} bytes, &[u32] takes {}",
        size_of::<&[u32; 3]>(),
        size_of::<&[u32]>()
    );
}
