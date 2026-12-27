// harness: run
//! Chapter 13: two threads, two locks, and safe code that never ends.

use std::sync::{Arc, Barrier, Mutex, mpsc};
use std::thread;
use std::time::Duration;

// ANCHOR: waiting
fn move_note(from: &Mutex<u32>, to: &Mutex<u32>, both_hold_one: &Barrier) {
    let mut from = from.lock().unwrap();
    both_hold_one.wait();
    let mut to = to.lock().unwrap();
    *from -= 5000;
    *to += 5000;
}
// ANCHOR_END: waiting

fn main() {
    let drawers = Arc::new((Mutex::new(20_000), Mutex::new(10_000), Barrier::new(2)));
    let (done, is_done) = mpsc::channel();
    for to_the_hall in [true, false] {
        let (drawers, done) = (Arc::clone(&drawers), done.clone());
        thread::spawn(move || {
            let (bar, hall, both_hold_one) = &*drawers;
            if to_the_hall {
                move_note(bar, hall, both_hold_one);
            } else {
                move_note(hall, bar, both_hold_one);
            }
            // The receiver is gone only when the program ends.
            let _ = done.send(());
        });
    }
    match is_done.recv_timeout(Duration::from_millis(500)) {
        Ok(()) => println!("both notes have been moved"),
        Err(_) => println!("after half a second, both threads are still waiting"),
    }
}
