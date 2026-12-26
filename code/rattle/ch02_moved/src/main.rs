//! Chapter 2: ordinary Rust that calls a function with a contract.

// ANCHOR: main
mod bill;

fn receipt(total: u32, guests: u32) -> String {
    if guests == 0 {
        return String::from("nobody to pay");
    }
    let (share, extra) = bill::divide(total, guests);
    format!("{share} cents each, and one more for {extra} of them")
}

fn main() {
    for guests in [0, 3, 4] {
        println!("{}", receipt(1000, guests));
    }
}
// ANCHOR_END: main
