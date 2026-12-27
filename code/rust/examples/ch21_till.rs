// harness: run
//! Chapter 21: the till of `code/rattle/ch21_till` and `ch21_day` in Rust, with tests for proofs.
use std::process::ExitCode;
use std::str::FromStr;

// ANCHOR: day
/// What can happen at the till, in cents.
#[derive(Clone, Copy, Debug)]
enum Event {
    Sale(u32),
    Refund(u32),
    Voucher(u32),
    Redeem(u32),
    Tip(u32),
}

/// Whose money it is that lies in the drawer.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Books {
    earned: u32,
    vouchers: u32,
    tips: u32,
}

/// A day that is not over. Rust can warn if nobody closes it, and it cannot insist.
#[must_use = "a day has to be closed"]
#[derive(Debug, Default)]
struct Day {
    books: Books,
    cash: u32,
}
// ANCHOR_END: day

/// The till has no room for more.
#[derive(Debug)]
struct Refused;

impl Day {
    /// Enters an event, or refuses it and changes nothing.
    fn enter(&mut self, event: Event) -> Result<(), Refused> {
        let Self { books, cash } = self;
        match event {
            Event::Sale(cents) => {
                *cash = cash.checked_add(cents).ok_or(Refused)?;
                books.earned += cents;
            }
            Event::Refund(cents) => {
                books.earned = books.earned.checked_sub(cents).ok_or(Refused)?;
                *cash -= cents;
            }
            Event::Voucher(cents) => {
                *cash = cash.checked_add(cents).ok_or(Refused)?;
                books.vouchers += cents;
            }
            Event::Redeem(cents) => {
                books.vouchers = books.vouchers.checked_sub(cents).ok_or(Refused)?;
                books.earned += cents;
            }
            Event::Tip(cents) => {
                *cash = cash.checked_add(cents).ok_or(Refused)?;
                books.tips += cents;
            }
        }
        debug_assert_eq!(*cash, books.earned + books.vouchers + books.tips);
        Ok(())
    }

    fn close(self) -> (u32, Books) {
        (self.cash, self.books)
    }
}

/// A whole day, or the number of the first line that cannot be.
fn whole_day(events: &[Event]) -> Result<Day, usize> {
    let mut day = Day::default();
    for (line, &event) in (1_usize..).zip(events) {
        day.enter(event).map_err(|Refused| line)?;
    }
    Ok(day)
}

impl FromStr for Event {
    type Err = String;

    fn from_str(line: &str) -> Result<Self, String> {
        let unreadable = || format!("I can't read this: {line}");
        let (word, cents) = line.split_once(' ').ok_or_else(unreadable)?;
        let cents = cents.parse().map_err(|_| unreadable())?;
        match word {
            "sale" => Ok(Self::Sale(cents)),
            "refund" => Ok(Self::Refund(cents)),
            "voucher" => Ok(Self::Voucher(cents)),
            "redeem" => Ok(Self::Redeem(cents)),
            "tip" => Ok(Self::Tip(cents)),
            _ => Err(unreadable()),
        }
    }
}

fn show(what: &str, cents: u32) {
    println!("{what:<9}{:>8}.{:02}", cents / 100, cents % 100);
}

fn main() -> Result<ExitCode, String> {
    let input = include_str!("../../rattle/ch21_day/input.txt");
    let events: Vec<Event> = input.lines().map(str::parse).collect::<Result<_, _>>()?;
    let day = match whole_day(&events) {
        Ok(day) => day,
        Err(line) => {
            println!("line {line} cannot be");
            return Ok(ExitCode::FAILURE);
        }
    };
    let (cash, books) = day.close();
    show("drawer", cash);
    show("earned", books.earned);
    show("vouchers", books.vouchers);
    show("tips", books.tips);
    Ok(ExitCode::SUCCESS)
}

// ANCHOR: tests
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wrong_line_has_a_number() {
        let day = [
            Event::Voucher(5000),
            Event::Redeem(1850),
            Event::Redeem(3200),
        ];
        assert_eq!(whole_day(&day).unwrap_err(), 3);
    }

    #[test]
    fn a_refund_does_not_take_the_guests_money() {
        assert_eq!(
            whole_day(&[Event::Voucher(5000), Event::Refund(100)]).unwrap_err(),
            2
        );
    }
}
// ANCHOR_END: tests
