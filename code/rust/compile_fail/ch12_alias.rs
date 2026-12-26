// harness: compile-fail E0499
//! With `&mut` the two places are always two.
// ANCHOR: code
fn write_both(p: &mut u8, q: &mut u8) -> u8 {
    *p = 1;
    *q = 2;
    *p
}

fn main() {
    let mut soup = 0;
    println!("{}", write_both(&mut soup, &mut soup));
}
// ANCHOR_END: code
