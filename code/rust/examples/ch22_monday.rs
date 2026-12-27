// harness: run
//! Chapter 22: the seven ideas of this book in plain Rust.
use std::io::{self, Write};
use std::num::NonZeroU32;

// ANCHOR: statement
/// What a fair split is. A change of this module needs a second person.
mod statement {
    /// The shares add up to the bill, and no two differ by more than a cent.
    pub fn is_fair(total: u32, shares: &[u32]) -> bool {
        let sum: u64 = shares.iter().copied().map(u64::from).sum();
        let (least, most) = (shares.iter().min(), shares.iter().max());
        sum == u64::from(total)
            && least
                .zip(most)
                .is_some_and(|(least, most)| most - least <= 1)
    }
}
// ANCHOR_END: statement

// ANCHOR: certificate
/// Shares that have been checked. Outside this module there is no other way to make one.
struct Fair(Vec<u32>);

impl Fair {
    fn check(total: u32, shares: Vec<u32>) -> Option<Self> {
        statement::is_fair(total, &shares).then_some(Self(shares))
    }
}
// ANCHOR_END: certificate

// ANCHOR: types
/// A discount of at most 100 percent.
#[derive(Clone, Copy)]
struct Percent(u8);

impl TryFrom<u8> for Percent {
    type Error = &'static str;

    fn try_from(percent: u8) -> Result<Self, Self::Error> {
        if percent <= 100 {
            Ok(Self(percent))
        } else {
            Err("more than everything")
        }
    }
}

/// `guests` cannot be zero, so there is nothing to check and nothing to go wrong.
fn split(total: u32, guests: NonZeroU32) -> Vec<u32> {
    let (share, extra) = (total / guests, total % guests);
    (0..guests.get())
        .map(|guest| share + u32::from(guest < extra))
        .collect()
}
// ANCHOR_END: types

// ANCHOR: operators
/// In this module, clippy refuses every `+`, `-` and `*` that could overflow.
#[deny(clippy::arithmetic_side_effects)]
mod money {
    use super::Percent;

    pub fn sum(amounts: &[u32]) -> Option<u32> {
        amounts
            .iter()
            .try_fold(0_u32, |sum, &cents| sum.checked_add(cents))
    }

    /// The discount is rounded down to a whole cent.
    pub fn after_discount(price: u32, percent: Percent) -> Option<u32> {
        let hundredths = u64::from(price).checked_mul(u64::from(percent.0))?;
        price.checked_sub(u32::try_from(hundredths / 100).ok()?)
    }
}
// ANCHOR_END: operators

// ANCHOR: forgotten
/// An open day. Whoever opens one has to close it.
#[must_use = "a day has to be closed"]
struct Day {
    cash: u32,
    closed: bool,
}

impl Day {
    fn open(cash: u32) -> Self {
        Self {
            cash,
            closed: false,
        }
    }

    fn close(mut self) -> u32 {
        self.closed = true;
        self.cash
    }
}

impl Drop for Day {
    fn drop(&mut self) {
        debug_assert!(
            self.closed || std::thread::panicking(),
            "nobody has closed this day"
        );
    }
}
// ANCHOR_END: forgotten

// ANCHOR: scope
/// Lends a day to `work` and closes it. The borrower can't keep it, and can't forget to close it.
fn with_day<T>(cash: u32, work: impl FnOnce(&mut Day) -> T) -> (T, u32) {
    let mut day = Day::open(cash);
    let done = work(&mut day);
    (done, day.close())
}
// ANCHOR_END: scope

// ANCHOR: effects
/// Writes where it is allowed to, and the signature says so.
fn report(out: &mut impl Write, cash: u32, shares: &Fair) -> io::Result<()> {
    writeln!(out, "in the drawer: {cash}")?;
    writeln!(out, "each pays: {:?}", shares.0)
}
// ANCHOR_END: effects

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bill = money::sum(&[1250, 980, 770]).ok_or("too much for a till")?;
    let bill = money::after_discount(bill, Percent::try_from(10)?).ok_or("too much")?;
    let guests = NonZeroU32::new(7).ok_or("nobody pays")?;
    let shares =
        Fair::check(bill, split(bill, guests)).ok_or("the split is not fair")?;

    let (tip, cash) = with_day(bill, |day| {
        day.cash += 300;
        300
    });
    report(&mut io::stdout(), cash, &shares)?;
    writeln!(io::stdout(), "tip: {tip}")?;
    Ok(())
}

// ANCHOR: tests
#[cfg(test)]
mod tests {
    use super::*;

    /// The statement, asked about many bills instead of one.
    #[test]
    fn every_small_bill_is_split_fairly() {
        for total in 0..2_000 {
            for guests in (1..40).filter_map(NonZeroU32::new) {
                assert!(statement::is_fair(total, &split(total, guests)));
            }
        }
    }
}
// ANCHOR_END: tests
