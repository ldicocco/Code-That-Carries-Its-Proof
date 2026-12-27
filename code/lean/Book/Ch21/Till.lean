/-!
Chapter 21: the statement of the till in Lean, where it can be run before there is a program.
First the draft with its two holes, then the statement that the crate `ch21_till` meets.
-/

namespace Ch21

-- ANCHOR: event
/-- What can happen at the till, in cents. -/
inductive Event where
  | sale (cents : Nat)
  | refund (cents : Nat)
  | voucher (cents : Nat)
  | redeem (cents : Nat)
  | tip (cents : Nat)

/-- Whose money it is that lies in the drawer. -/
structure Books where
  earned : Nat := 0
  vouchers : Nat := 0
  tips : Nat := 0
  deriving DecidableEq, Repr

def cash (books : Books) : Nat := books.earned + books.vouchers + books.tips
-- ANCHOR_END: event

open Event

-- ANCHOR: money
def paidIn : Event → Nat
  | sale cents | voucher cents | tip cents => cents
  | refund _ | redeem _ => 0

def paidOut : Event → Nat
  | refund cents => cents
  | _ => 0

/-- No cent is lost, if `run` says what lies in the drawer after a day. -/
def NoCentLost (run : List Event → Option Books) : Prop :=
  ∀ events books, run events = some books →
    (events.map paidIn).sum = cash books + (events.map paidOut).sum
-- ANCHOR_END: money

/-- The till counts up to 42,949,672.95. -/
def ifItFits (books : Books) : Option Books :=
  if cash books < 2 ^ 32 then some books else none

namespace Draft

-- ANCHOR: draft
def apply (books : Books) : Event → Option Books
  | sale cents => ifItFits { books with earned := books.earned + cents }
  | voucher cents => ifItFits { books with vouchers := books.vouchers + cents }
  | tip cents => ifItFits { books with tips := books.tips + cents }
  | refund cents => some { books with earned := books.earned - cents }
  | redeem cents =>
    if cents ≤ books.vouchers then
      some { books with earned := books.earned + cents, vouchers := books.vouchers - cents }
    else none

def run (events : List Event) : Option Books := events.foldlM apply {}

#guard run [sale 2750, voucher 5000, redeem 1850] =
  some { earned := 4600, vouchers := 3150 }
#guard run [sale 2750, refund 650] = some { earned := 2100 }
#guard run [voucher 5000, redeem 5001] = none
-- ANCHOR_END: draft

-- ANCHOR: hole
/-- A guest gets 20 euros back for a dish that cost 5. -/
theorem a_cent_is_lost : ¬ NoCentLost run := fun h =>
  absurd (h [sale 500, refund 2000] {} rfl) (by decide)
-- ANCHOR_END: hole

end Draft

-- ANCHOR: apply
def apply (books : Books) : Event → Option Books
  | sale cents => ifItFits { books with earned := books.earned + cents }
  | voucher cents => ifItFits { books with vouchers := books.vouchers + cents }
  | tip cents => ifItFits { books with tips := books.tips + cents }
  | refund cents =>
    if cents ≤ books.earned then some { books with earned := books.earned - cents }
    else none
  | redeem cents =>
    if cents ≤ books.vouchers then
      some { books with earned := books.earned + cents, vouchers := books.vouchers - cents }
    else none
-- ANCHOR_END: apply

/-- One event moves as much money as it says. -/
theorem one_event {before after : Books} {event : Event} (h : apply before event = some after) :
    cash before + paidIn event = cash after + paidOut event := by
  cases event <;> simp only [apply, ifItFits, Option.ite_none_right_eq_some, Option.some.injEq] at h <;>
    obtain ⟨_, rfl⟩ := h <;> simp only [cash, paidIn, paidOut] <;> omega

-- ANCHOR: law
theorem law (events : List Event) (before after : Books)
    (h : events.foldlM apply before = some after) :
    cash before + (events.map paidIn).sum = cash after + (events.map paidOut).sum := by
  induction events generalizing before with
  | nil => simp_all
  | cons event rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨next, first, later⟩ := h
    have := one_event first
    have := ih next later
    simp only [List.map_cons, List.sum_cons]
    omega

theorem no_cent_lost : NoCentLost (·.foldlM apply {}) := fun events books h => by
  simpa [cash] using law events {} books h
-- ANCHOR_END: law

-- ANCHOR: run
/-- The books after a list of events, or the number of the first line that cannot be. -/
def run (line : Nat) : List Event → Books → Except Nat Books
  | [], books => .ok books
  | event :: rest, books =>
    match apply books event with
    | none => .error line
    | some next => run (line + 1) rest next
-- ANCHOR_END: run

-- ANCHOR: two_clauses
/-- The contract of the first draft: right books, or an error if there are none. -/
structure TwoClauses (day : List Event → Except Nat Books) : Prop where
  good : ∀ events books, day events = .ok books → events.foldlM apply {} = some books
  bad : ∀ events line, day events = .error line → events.foldlM apply {} = none

/-- Whatever is wrong, it is in line 0. -/
def shrug (events : List Event) : Except Nat Books :=
  match events.foldlM apply {} with
  | some books => .ok books
  | none => .error 0

theorem shrug_is_accepted : TwoClauses shrug := by
  constructor <;> intro events _ h <;> unfold shrug at h <;> split at h <;> simp_all
-- ANCHOR_END: two_clauses

end Ch21
