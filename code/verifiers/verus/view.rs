//! Chapter 7: the till and its model once more, for Verus.
use vstd::prelude::*;

verus! {

// ANCHOR: view
pub struct Till {
    cents: u32,
    euros: u32,
}

impl View for Till {
    type V = nat;

    closed spec fn view(&self) -> nat {
        (self.cents + 100 * self.euros) as nat
    }
}

impl Till {
    pub fn put_euro(&mut self)
        requires old(self)@ + 100 < 0x1_0000_0000,
        ensures final(self)@ == old(self)@ + 100,
    {
        self.euros += 1;
    }
}
// ANCHOR_END: view

impl Till {
    pub fn change(&mut self) -> bool
        requires old(self)@ < 0x1_0000_0000,
        ensures final(self)@ == old(self)@,
    {
        if self.cents < 100 {
            return false;
        }
        self.cents -= 100;
        self.euros += 1;
        true
    }
}

// ANCHOR: equality
proof fn same_amount_other_coins(some: Till, other: Till)
    requires
        some.cents == 100 && some.euros == 0,
        other.cents == 0 && other.euros == 1,
    ensures
        some@ == other@,
        some != other,
{
}
// ANCHOR_END: equality

fn main() {
}

} // verus!
