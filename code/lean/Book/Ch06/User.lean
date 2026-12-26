module

import Book.Ch06.Closed

/-! Chapter 6: what another module can do with it. -/

namespace Ch06

-- ANCHOR: user
#guard_msgs (drop error) in
example : withTip 1000 = 1100 := rfl   -- refused: the body is not visible here

example : withoutTip 1000 = 1000 := rfl

example (bill : Nat) (some_bill : 0 < bill) : 0 < withTip bill :=
  Nat.lt_of_lt_of_le some_bill (le_withTip bill)
-- ANCHOR_END: user

end Ch06
