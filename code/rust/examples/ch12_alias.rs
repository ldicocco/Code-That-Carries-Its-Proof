// harness: run
//! Chapter 12: two pointers, and one or two places.

// ANCHOR: raw
/// Writes through both pointers, and reads through the first.
///
/// # Safety
///
/// Both pointers must be valid for reads and writes. They may be equal.
unsafe fn write_both(p: *mut u8, q: *mut u8) -> u8 {
    // SAFETY: the caller promises that both are valid.
    unsafe {
        *p = 1;
        *q = 2;
        *p
    }
}

fn main() {
    let (mut soup, mut cake) = (0, 0);
    let (p, q) = (&raw mut soup, &raw mut cake);
    // SAFETY: both point to live variables of this function.
    let (apart, same) = unsafe { (write_both(p, q), write_both(p, p)) };
    println!("two places: {apart}, one place: {same}");
}
// ANCHOR_END: raw
