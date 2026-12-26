// harness: compile-fail "generic parameters may not be used in const operations"
//! Joining two tables, with a type that says how many guests there are afterward.
// ANCHOR: code
fn join<T, const N: usize, const M: usize>(a: [T; N], b: [T; M]) -> [T; N + M] {
    let mut all = a.into_iter().chain(b);
    std::array::from_fn(|_| all.next().unwrap())
}
// ANCHOR_END: code

fn main() {
    println!("{:?}", join([1, 2], [3]));
}
