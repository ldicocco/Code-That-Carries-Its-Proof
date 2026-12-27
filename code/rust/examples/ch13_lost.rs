// harness: run
//! Chapter 13: every access is under the lock, and a guest is lost.

use std::sync::{Barrier, Mutex};
use std::thread;

// ANCHOR: enter
fn enter(guests: &Mutex<u32>, both_have_read: &Barrier) {
    let before = *guests.lock().unwrap();
    both_have_read.wait();
    *guests.lock().unwrap() = before + 1;
}
// ANCHOR_END: enter

fn main() {
    let guests = Mutex::new(0);
    let both_have_read = Barrier::new(2);
    thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| enter(&guests, &both_have_read));
        }
    });
    println!(
        "two guests came in, and the till says {}",
        guests.lock().unwrap()
    );
}
