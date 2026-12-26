// harness: run
//! Chapter 9: what a sort does with an order that is none.
//!
//! Run with: `cargo run --example ch09_unlawful`
use std::cmp::Ordering;
use std::panic;

// ANCHOR: type
/// A wine, and its price if somebody has entered it.
#[derive(Clone, Copy)]
struct Wine {
    price: Option<u32>,
}

impl Ord for Wine {
    /// Without two prices there is nothing to compare.
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.price, other.price) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => Ordering::Equal,
        }
    }
}
// ANCHOR_END: type

impl PartialEq for Wine {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Wine {}

impl PartialOrd for Wine {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// ANCHOR: main
/// A list of this length in which every third wine has no price.
fn cellar(length: u32) -> Vec<Wine> {
    (0..length)
        .map(|i| Wine {
            price: (i % 3 != 0).then_some(i * 37 % 101),
        })
        .collect()
}

/// Whether the prices that are there go up.
fn goes_up(wines: &[Wine]) -> bool {
    wines.iter().filter_map(|wine| wine.price).is_sorted()
}

fn main() {
    let mut few =
        [Some(30), None, Some(20), None, Some(10)].map(|price| Wine { price });
    few.sort();
    println!("{:?}", few.map(|wine| wine.price));

    panic::set_hook(Box::new(|info| {
        println!("panic: {}", info.payload_as_str().unwrap_or("?"))
    }));
    for length in [21, 200] {
        let sorted = panic::catch_unwind(|| {
            let mut wines = cellar(length);
            wines.sort();
            wines
        });
        if let Ok(wines) = sorted {
            println!("{length} wines, in order: {}", goes_up(&wines));
        }
    }
}
// ANCHOR_END: main
