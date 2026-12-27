// harness: run
//! A producer that nobody trusts and a checker that anybody can read: greatest common
//! divisors with a certificate.
//!
//! Run with: `cargo run --example ch01_certificate`

// ANCHOR: certificate
/// The claim that `gcd` is the greatest common divisor of two numbers `a` and `b`, with
/// two numbers that prove it: `x * a + y * b == gcd`.
#[derive(Debug, Clone, Copy)]
struct Certificate {
    gcd: i64,
    x: i64,
    y: i64,
}
// ANCHOR_END: certificate

// ANCHOR: check
/// Accepts only a correct answer, whoever computed it.
///
/// `gcd` divides both numbers, so it is a common divisor. Any common divisor of `a` and
/// `b` divides `x * a + y * b`, which is `gcd`, so none is greater. A sum that does not fit
/// into an `i64` proves nothing, so it is refused.
fn check(a: i64, b: i64, claim: Certificate) -> bool {
    let Certificate { gcd, x, y } = claim;
    let sum = x
        .checked_mul(a)
        .zip(y.checked_mul(b))
        .and_then(|(xa, yb)| xa.checked_add(yb));
    gcd > 0 && a % gcd == 0 && b % gcd == 0 && sum == Some(gcd)
}
// ANCHOR_END: check

// ANCHOR: producer
/// Euclid's algorithm, which also keeps track of the two factors. The checker does not
/// need to know how it works.
fn euclid(a: i64, b: i64) -> Certificate {
    if b == 0 {
        return Certificate { gcd: a, x: 1, y: 0 };
    }
    let Certificate { gcd, x, y } = euclid(b, a % b);
    Certificate {
        gcd,
        x: y,
        y: x - a / b * y,
    }
}
// ANCHOR_END: producer

fn main() {
    let (a, b) = (1071, 462);
    let honest = euclid(a, b);
    let common_but_not_greatest = Certificate { gcd: 7, ..honest };
    let guess = Certificate {
        gcd: 21,
        x: 1,
        y: -2,
    };
    // In 64 bits that wrap around, `x * 1071` is 7.
    let wraps = Certificate {
        gcd: 7,
        x: 6_028_347_736_506_389_417,
        y: 0,
    };

    for claim in [honest, common_but_not_greatest, guess, wraps] {
        let verdict = if check(a, b, claim) {
            "accepted"
        } else {
            "refused"
        };
        println!("{verdict}: {claim:?}");
    }
}
