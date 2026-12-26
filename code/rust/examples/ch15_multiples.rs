// harness: run
//! Chapter 15: a certificate for linear arithmetic, its checker, and a clumsy search.

// ANCHOR: check
/// Stands for `coefficients[0]·x + coefficients[1]·y + constant ≥ 0`.
#[derive(Clone, Copy)]
struct Fact {
    coefficients: [i64; 2],
    constant: i64,
}

/// Whether the facts, each taken `times` times, add up to "a negative number ≥ 0".
fn is_contradiction(facts: &[Fact], times: &[u32]) -> bool {
    let sum = |part: &dyn Fn(&Fact) -> i64| -> i64 {
        facts
            .iter()
            .zip(times)
            .map(|(fact, &n)| i64::from(n) * part(fact))
            .sum()
    };
    (0..2).all(|i| sum(&|fact| fact.coefficients[i]) == 0)
        && sum(&|fact| fact.constant) < 0
}
// ANCHOR_END: check

// ANCHOR: search
/// Tries all ways to take each of the facts at most `most` times.
fn search(facts: &[Fact], most: u32) -> Option<Vec<u32>> {
    let base = most + 1;
    (0..base.pow(facts.len() as u32))
        .map(|n| {
            (0..facts.len() as u32)
                .map(|i| n / base.pow(i) % base)
                .collect::<Vec<_>>()
        })
        .find(|times| is_contradiction(facts, times))
}
// ANCHOR_END: search

fn fact(x: i64, y: i64, constant: i64) -> Fact {
    Fact {
        coefficients: [x, y],
        constant,
    }
}

fn main() {
    // ANCHOR: coffee
    // Two coffees and three cakes for at most 12 euros. Neither costs less than 3.
    let coffee = [fact(-2, -3, 12), fact(1, 0, -3), fact(0, 1, -3)];
    println!("coffee and cake: {:?}", search(&coffee, 9));
    // ANCHOR_END: coffee

    // ANCHOR: parity
    // An even number that is odd: 2x ≥ 2y + 1 and 2x ≤ 2y + 1.
    let parity = [fact(2, -2, -1), fact(-2, 2, 1)];
    println!("even and odd:    {:?}", search(&parity, 9));
    // ANCHOR_END: parity
}
