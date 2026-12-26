//! Chapter 2: `refused/ch02_tip` in the Rust dialect. The sum is checked when it runs.

fn add_tip(total: u32, tip: u32) -> u32 {
    total + tip
}

fn main() {
    println!("{}", add_tip(4_294_967_295, 1));
}
