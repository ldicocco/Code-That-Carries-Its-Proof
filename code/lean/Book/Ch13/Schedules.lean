/-! Chapter 13: every schedule, one invariant, and nobody waits forever. -/

namespace Ch13

-- ANCHOR: schedules
inductive Side where
  | left | right
deriving DecidableEq, Repr

/-- All orders in which two threads can take `l` and `r` steps. -/
def schedules : Nat → Nat → List (List Side)
  | 0, r => [List.replicate r .right]
  | l + 1, 0 => [List.replicate (l + 1) .left]
  | l + 1, r + 1 =>
    (schedules l (r + 1)).map (.left :: ·) ++ (schedules (l + 1) r).map (.right :: ·)

#guard (schedules 2 2).length = 6
#guard (schedules 5 5).length = 252
#guard (schedules 8 8).length = 12870
-- ANCHOR_END: schedules

-- ANCHOR: lost
/-- Each thread reads the count, and in a second step writes what it read, plus one. -/
structure Split where
  guests : Nat := 0
  leftRead : Option Nat := none
  rightRead : Option Nat := none

def Split.step (s : Split) : Side → Split
  | .left => match s.leftRead with
    | none => { s with leftRead := some s.guests }
    | some n => { s with guests := n + 1 }
  | .right => match s.rightRead with
    | none => { s with rightRead := some s.guests }
    | some n => { s with guests := n + 1 }

def Split.run (order : List Side) : Nat := (order.foldl Split.step {}).guests

#guard (schedules 2 2).map Split.run = [2, 1, 1, 1, 1, 2]
-- ANCHOR_END: lost

-- ANCHOR: slips
/-- The count under the lock, and what each door has on its slip. -/
structure Evening where
  guests : Nat := 0
  left : Nat := 0
  right : Nat := 0

def Evening.step (e : Evening) : Side → Evening
  | .left => { e with guests := e.guests + 1, left := e.left + 1 }
  | .right => { e with guests := e.guests + 1, right := e.right + 1 }

def Evening.AddsUp (e : Evening) : Prop := e.guests = e.left + e.right

theorem step_adds_up (e : Evening) (side : Side) (h : e.AddsUp) : (e.step side).AddsUp := by
  cases side <;> simp_all [Evening.AddsUp, Evening.step] <;> omega

/-- For every schedule, and there is no word about schedules in the proof. -/
theorem run_adds_up (order : List Side) (e : Evening) (h : e.AddsUp) :
    (order.foldl Evening.step e).AddsUp := by
  induction order generalizing e with
  | nil => exact h
  | cons side _ ih => exact ih _ (step_adds_up e side h)
-- ANCHOR_END: slips

-- ANCHOR: levels
/-- `waits t` is the level of the lock that `t` waits for. `holder n` has the lock of level `n`.
If everybody waits only below what they hold, then somebody is not waiting. -/
theorem someone_runs {Thread : Type} (waits : Thread → Option Nat) (holder : Nat → Thread)
    (order : ∀ held next, waits (holder held) = some next → next < held) (thread : Thread) :
    ∃ t, waits t = none := by
  have below (n : Nat) : ∃ t, waits t = none := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      cases h : waits (holder n) with
      | none => exact ⟨_, h⟩
      | some next => exact ih next (order n next h)
  cases h : waits thread with
  | none => exact ⟨_, h⟩
  | some n => exact below n
-- ANCHOR_END: levels

end Ch13
