/-!
# Chapter 18 · An untrusted pass with a proved check

Register allocation for code without jumps. The search is not trusted; `check` is proved.
-/

namespace Ch18.Validate

-- ANCHOR: lines
inductive Op
  | add | sub | mul
  deriving DecidableEq

def Op.eval : Op → Int → Int → Int
  | add => (· + ·)
  | sub => (· - ·)
  | mul => (· * ·)

/-- `dst := left op right`. Places are variables before the pass, registers after it. -/
structure Line (Place : Type) where
  dst : Place
  op : Op
  left : Place
  right : Place

variable {Place : Type} [DecidableEq Place]

def step (store : Place → Int) (line : Line Place) : Place → Int :=
  fun place =>
    if place = line.dst then
      line.op.eval (store line.left) (store line.right)
    else
      store place

def run (code : List (Line Place)) (store : Place → Int) : Place → Int :=
  code.foldl step store
-- ANCHOR_END: lines

-- ANCHOR: check
abbrev Var := String
abbrev Reg := Fin 4

/-- Each pair says: this variable's value is in this register. -/
abbrev Facts := List (Var × Reg)

/-- What must hold before the two lines, for `after` to hold behind them. -/
def before (v : Line Var) (r : Line Reg) (after : Facts) : Option Facts :=
  let others := after.filter (· ≠ (v.dst, r.dst))
  if v.op = r.op ∧ ∀ fact ∈ others, fact.1 ≠ v.dst ∧ fact.2 ≠ r.dst then
    some ((v.left, r.left) :: (v.right, r.right) :: others)
  else
    none

/-- Goes through both programs from the end to the start. -/
def check : List (Line Var) → List (Line Reg) → Facts → Option Facts
  | [], [], after => some after
  | v :: vs, r :: rs, after => (check vs rs after).bind (before v r)
  | _, _, _ => none
-- ANCHOR_END: check

-- ANCHOR: sound
def Hold (facts : Facts) (vars : Var → Int) (regs : Reg → Int) : Prop :=
  ∀ fact ∈ facts, vars fact.1 = regs fact.2

theorem before_sound {v : Line Var} {r : Line Reg} {after first : Facts}
    (ok : before v r after = some first) {vars : Var → Int} {regs : Reg → Int}
    (start : Hold first vars regs) : Hold after (step vars v) (step regs r) := by
  simp only [before] at ok
  split at ok
  case isFalse => contradiction
  case isTrue good =>
    obtain ⟨same_op, apart⟩ := good
    cases ok
    have left := start (v.left, r.left) (by simp)
    have right := start (v.right, r.right) (by simp)
    intro fact mem
    by_cases this_one : fact = (v.dst, r.dst)
    · simp_all [step]
    · have other : fact ∈ after.filter (· ≠ (v.dst, r.dst)) := by simp_all
      have ⟨var_ne, reg_ne⟩ := apart fact other
      simpa [step, var_ne, reg_ne] using start fact (by simp_all)

theorem check_sound {vs : List (Line Var)} {rs : List (Line Reg)} {after first : Facts}
    (ok : check vs rs after = some first) {vars : Var → Int} {regs : Reg → Int}
    (start : Hold first vars regs) : Hold after (run vs vars) (run rs regs) := by
  induction vs generalizing rs first vars regs with
  | nil =>
    cases rs with
    | nil => cases ok; exact start
    | cons => contradiction
  | cons v vs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨middle, later, now⟩ := Option.bind_eq_some_iff.mp ok
      exact ih later (before_sound now start)
-- ANCHOR_END: sound

-- ANCHOR: compile
/-- Code for registers, and the register that has the result. -/
abbrev Allocated := List (Line Reg) × Reg

/-- Anything that makes a proposal. -/
abbrev Search := Facts → (result : Var) → List (Line Var) → Option Allocated

def compile (search : Search) (inputs : Facts) (result : Var) (code : List (Line Var)) :
    Option Allocated := do
  let (proposal, out) ← search inputs result code
  let needed ← check code proposal [(result, out)]
  guard (∀ fact ∈ needed, fact ∈ inputs)
  return (proposal, out)
-- ANCHOR_END: compile

-- ANCHOR: correct
theorem compile_correct (search : Search) {inputs : Facts} {result : Var}
    {code : List (Line Var)} {target : List (Line Reg)} {out : Reg}
    (done : compile search inputs result code = some (target, out))
    {vars : Var → Int} {regs : Reg → Int} (start : Hold inputs vars regs) :
    run target regs out = run code vars result := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨⟨proposal, place⟩, _, needed, ok, _, given, same⟩ := done
  cases same
  have given : ∀ fact ∈ needed, fact ∈ inputs := by simpa [guard] using given
  have facts := check_sound ok fun fact mem => start fact (given fact mem)
  exact (facts (result, place) (by simp)).symm
-- ANCHOR_END: correct

-- ANCHOR: search
/-- Puts each result in the first register that nobody needs any more. No theorem is
about this function, and `partial` hides it from the logic. -/
partial def firstFree : Search
  | places, result, [] => return ([], ← places.lookup result)
  | places, result, line :: rest => do
    let left ← places.lookup line.left
    let right ← places.lookup line.right
    let needed (x : Var) := x == result || rest.any fun l => l.left == x || l.right == x
    let live := places.filter fun (x, _) => x != line.dst && needed x
    let dst ← (List.finRange 4).find? fun reg => live.all (·.2 != reg)
    let (code, out) ← firstFree ((line.dst, dst) :: live) result rest
    return (⟨dst, line.op, left, right⟩ :: code, out)
-- ANCHOR_END: search

-- ANCHOR: careless
/-- Puts everything in register 0. -/
def careless : Search := fun places _ code => do
  let lines ← code.mapM fun line => do
    return ⟨0, line.op, (places.lookup line.left).getD 0, (places.lookup line.right).getD 0⟩
  return (lines, 0)
-- ANCHOR_END: careless

-- ANCHOR: example
def table : List (Line Var) :=
  [⟨"drinks", .mul, "coffees", "price"⟩,
   ⟨"sweets", .mul, "cakes", "cost"⟩,
   ⟨"total", .add, "drinks", "sweets"⟩]

def inputs : Facts := [("coffees", 0), ("price", 1), ("cakes", 2), ("cost", 3)]
-- ANCHOR_END: example

def Op.sign : Op → String
  | add => "+"
  | sub => "-"
  | mul => "*"

def shown : Option Allocated → String
  | none => "refused"
  | some (code, out) =>
    let lines := code.map fun l => s!"r{l.dst} := r{l.left} {l.op.sign} r{l.right}"
    "\n".intercalate (lines ++ [s!"result in r{out}"])

-- ANCHOR: results
/--
info: r0 := r0 * r1
r1 := r2 * r3
r0 := r0 + r1
result in r0
-/
#guard_msgs in
#eval IO.println (shown (compile firstFree inputs "total" table))

/-- info: refused -/
#guard_msgs in
#eval IO.println (shown (compile careless inputs "total" table))
-- ANCHOR_END: results

end Ch18.Validate
