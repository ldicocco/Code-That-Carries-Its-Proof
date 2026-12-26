module

/-! Chapter 6: a definition whose body stays inside its module. -/

namespace Ch06

-- ANCHOR: closed
public def withTip (cents : Nat) : Nat := cents + cents / 10

public theorem le_withTip (cents : Nat) : cents ≤ withTip cents := by
  simp only [withTip]; omega
-- ANCHOR_END: closed

-- ANCHOR: exposed
@[expose] public def withoutTip (cents : Nat) : Nat := cents
-- ANCHOR_END: exposed

end Ch06
