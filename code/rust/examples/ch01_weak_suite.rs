// harness: run
//! Four ways to split a bill, three of them wrong, against a test suite that passes them
//! all, and against the property that the suite meant.
//!
//! Run with: `cargo run --example ch01_weak_suite`

// ANCHOR: candidates
/// Divides and forgets the remainder.
fn naive(total: u32, guests: u32) -> Vec<u32> {
    vec![total / guests; guests as usize]
}

/// Gives the whole remainder to the last guest.
fn last_pays(total: u32, guests: u32) -> Vec<u32> {
    let mut shares = naive(total, guests);
    if let Some(last) = shares.last_mut() {
        *last += total % guests;
    }
    shares
}

/// Rounds every share up.
fn round_up(total: u32, guests: u32) -> Vec<u32> {
    vec![total.div_ceil(guests); guests as usize]
}

/// Spreads the remainder, one cent each, over the first guests.
fn spread(total: u32, guests: u32) -> Vec<u32> {
    let (share, extra) = (total / guests, total % guests);
    (0..guests)
        .map(|guest| share + u32::from(guest < extra))
        .collect()
}
// ANCHOR_END: candidates

type Split = fn(u32, u32) -> Vec<u32>;

// ANCHOR: suite
/// The suite that came with the code.
fn suite(split: Split) -> bool {
    split(1000, 4) == [250, 250, 250, 250]
        && split(90, 3) == [30, 30, 30]
        && split(1000, 3).len() == 3
        && split(1000, 3).iter().sum::<u32>().abs_diff(1000) <= 2
}
// ANCHOR_END: suite

// ANCHOR: property
/// What a fair split is, for one bill.
fn fair(total: u32, guests: u32, shares: &[u32]) -> bool {
    let least = shares.iter().min();
    let most = shares.iter().max();
    shares.len() == guests as usize
        && shares.iter().copied().map(u64::from).sum::<u64>() == u64::from(total)
        && least
            .zip(most)
            .is_some_and(|(least, most)| most - least <= 1)
}

/// The first small bill that a function splits unfairly.
fn counterexample(split: Split) -> Option<(u32, u32, Vec<u32>)> {
    (0..=200)
        .flat_map(|total| (1..=12).map(move |guests| (total, guests)))
        .map(|(total, guests)| (total, guests, split(total, guests)))
        .find(|(total, guests, shares)| !fair(*total, *guests, shares))
}
// ANCHOR_END: property

fn main() {
    let candidates: [(&str, Split); 4] = [
        ("naive", naive),
        ("last_pays", last_pays),
        ("round_up", round_up),
        ("spread", spread),
    ];
    println!("{:<10} {:<6} first unfair bill", "function", "suite");
    for (name, split) in candidates {
        let verdict = if suite(split) { "passes" } else { "fails" };
        match counterexample(split) {
            Some((total, guests, shares)) => {
                println!("{name:<10} {verdict:<6} {total} for {guests}: {shares:?}");
            }
            None => println!("{name:<10} {verdict:<6} none up to 200 cents, 12 guests"),
        }
    }
}
