// harness: run
//! Chapter 14: a kernel for the logic of implication, and a search that knows nothing.

use std::{fmt, rc::Rc};

// ANCHOR: types
#[derive(Clone, PartialEq, Eq)]
enum Prop {
    Atom(&'static str),
    Implies(Rc<Prop>, Rc<Prop>),
}

#[derive(Clone)]
enum Proof {
    /// The assumption with this number, counted from the outermost.
    Assumed(usize),
    /// Assume a proposition, and prove something with it.
    Assume(Prop, Rc<Proof>),
    /// From a proof of `a → b` and a proof of `a`: `b`.
    Apply(Rc<Proof>, Rc<Proof>),
}
// ANCHOR_END: types

// ANCHOR: kernel
/// What `proof` proves under the assumptions `known`, or `None` if it is no proof.
fn check(known: &mut Vec<Prop>, proof: &Proof) -> Option<Prop> {
    match proof {
        Proof::Assumed(n) => known.get(*n).cloned(),
        Proof::Assume(a, body) => {
            known.push(a.clone());
            let b = check(known, body);
            known.pop();
            Some(implies(a.clone(), b?))
        }
        Proof::Apply(f, x) => match check(known, f)? {
            Prop::Implies(a, b) if check(known, x)? == *a => Some((*b).clone()),
            _ => None,
        },
    }
}
// ANCHOR_END: kernel

fn implies(a: Prop, b: Prop) -> Prop {
    Prop::Implies(Rc::new(a), Rc::new(b))
}

// ANCHOR: search
/// Every term with `size` nodes, sensible or not. It assumes only propositions in `parts`.
fn guesses(size: usize, depth: usize, parts: &[Prop]) -> Vec<Proof> {
    if size == 1 {
        return (0..depth).map(Proof::Assumed).collect();
    }
    let smaller = |size, depth| guesses(size, depth, parts).into_iter().map(Rc::new);
    let mut all = Vec::new();
    for body in smaller(size - 1, depth + 1) {
        all.extend(
            parts
                .iter()
                .map(|a| Proof::Assume(a.clone(), Rc::clone(&body))),
        );
    }
    for left in 1..size - 1 {
        let arguments: Vec<_> = smaller(size - 1 - left, depth).collect();
        for f in smaller(left, depth) {
            all.extend(
                arguments
                    .iter()
                    .map(|x| Proof::Apply(Rc::clone(&f), Rc::clone(x))),
            );
        }
    }
    all
}
// ANCHOR_END: search

impl Prop {
    fn parts(&self) -> Vec<Prop> {
        let mut parts = vec![self.clone()];
        if let Prop::Implies(a, b) = self {
            for part in a.parts().into_iter().chain(b.parts()) {
                if !parts.contains(&part) {
                    parts.push(part);
                }
            }
        }
        parts
    }
}

impl fmt::Display for Prop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Prop::Atom(name) => f.write_str(name),
            Prop::Implies(a, b) if matches!(**a, Prop::Implies(..)) => {
                write!(f, "({a}) → {b}")
            }
            Prop::Implies(a, b) => write!(f, "{a} → {b}"),
        }
    }
}

impl fmt::Display for Proof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn show(
            proof: &Proof,
            depth: usize,
            f: &mut fmt::Formatter<'_>,
        ) -> fmt::Result {
            match proof {
                Proof::Assumed(n) => write!(f, "h{n}"),
                Proof::Assume(_, body) => {
                    write!(f, "λ h{depth}. ")?;
                    show(body, depth + 1, f)
                }
                Proof::Apply(g, x) => {
                    f.write_str("(")?;
                    show(g, depth, f)?;
                    f.write_str(" ")?;
                    show(x, depth, f)?;
                    f.write_str(")")
                }
            }
        }
        show(self, 0, f)
    }
}

// ANCHOR: main
fn try_to_prove(goal: &Prop, largest: usize) {
    let parts = goal.parts();
    let mut tried = 0;
    let found = (1..=largest)
        .flat_map(|size| guesses(size, 0, &parts))
        .find(|guess| {
            tried += 1;
            check(&mut Vec::new(), guess).as_ref() == Some(goal)
        });
    match found {
        Some(proof) => println!("{goal}\n    guess {tried}: {proof}"),
        None => println!("{goal}\n    none of {tried} guesses is a proof"),
    }
}
// ANCHOR_END: main

fn main() {
    let [a, b, c] = ["A", "B", "C"].map(Prop::Atom);
    let ab = implies(a.clone(), b.clone());
    let peirce = implies(implies(ab.clone(), a.clone()), a.clone());

    try_to_prove(&implies(a.clone(), implies(b.clone(), a.clone())), 5);
    try_to_prove(&implies(a.clone(), implies(ab.clone(), b)), 5);
    try_to_prove(&implies(a, implies(ab, c)), 6);
    try_to_prove(&peirce, 6);
}
