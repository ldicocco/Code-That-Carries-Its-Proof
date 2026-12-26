//! Chapter 2: ordinary Rust that calls a function with a contract, and does not check.

mod bill;

fn receipt(total: u32, guests: u32) -> String {
    let (share, extra) = bill::divide(total, guests);
    format!("{share} cents each, and one more for {extra} of them")
}

fn main() {
    for guests in [0, 3, 4] {
        println!("{}", receipt(1000, guests));
    }
}
