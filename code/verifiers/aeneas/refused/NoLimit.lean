import Aeneas
import Till

/-!
# Chapter 17 · Nobody has said how many guests there may be

The statement of `SplitFair.lean` without `few`. The proof stops at the first division.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace till

-- ANCHOR: no_limit
example (total : U32) (shares : Slice U32) (some_guest : 0 < shares.length) :
    split_into total shares ⦃ out => out.length = shares.length ⦄ := by
  unfold split_into
  step
  step
-- ANCHOR_END: no_limit

end till
