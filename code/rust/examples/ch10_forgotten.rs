// harness: run
//! Chapter 10: three ways to notice that a value was forgotten, and how each one is avoided.
//!
//! Run with: `cargo run --example ch10_forgotten`
use std::{mem, panic};

// ANCHOR: must_use
#[must_use = "a voucher has to be redeemed"]
struct Voucher {
    cents: u32,
}

fn sell(cents: u32) -> Voucher {
    Voucher { cents }
}

fn redeem(voucher: Voucher) -> u32 {
    voucher.cents
}
// ANCHOR_END: must_use

// ANCHOR: rollback
/// A sale that is not booked when it goes out of scope.
struct Sale<'a> {
    till: &'a mut u32,
    cents: u32,
    booked: bool,
}

impl Sale<'_> {
    fn book(mut self) {
        *self.till += self.cents;
        self.booked = true;
    }
}

impl Drop for Sale<'_> {
    fn drop(&mut self) {
        if !self.booked {
            println!("nobody booked {} cents, so they are gone", self.cents);
        }
    }
}

fn serve(till: &mut u32, soup: Option<u32>, fish: Option<u32>) -> Option<()> {
    let mut sale = Sale {
        till,
        cents: soup?,
        booked: false,
    };
    sale.cents += fish?;
    sale.book();
    Some(())
}
// ANCHOR_END: rollback

// ANCHOR: bomb
/// Panics if it is dropped.
struct Bomb;

impl Drop for Bomb {
    fn drop(&mut self) {
        panic!("this value must be used");
    }
}
// ANCHOR_END: bomb

fn main() {
    // ANCHOR: silent
    println!("redeemed: {}", redeem(sell(5000)));
    let _ = sell(5000);
    drop(sell(5000));
    // ANCHOR_END: silent

    // ANCHOR: served
    let mut till = 0;
    serve(&mut till, Some(650), Some(2100));
    serve(&mut till, Some(650), None);
    println!("in the till: {till}");
    // ANCHOR_END: served

    // ANCHOR: bombs
    panic::set_hook(Box::new(|info| {
        println!("panic: {}", info.payload_as_str().unwrap_or("?"))
    }));
    let dropped = panic::catch_unwind(|| drop(Bomb));
    println!("noticed: {}", dropped.is_err());
    mem::forget(Bomb);
    // ANCHOR_END: bombs
}
