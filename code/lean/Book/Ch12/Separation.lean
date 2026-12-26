/-!
# Chapter 12 · A separation logic to think with

Assertions say what somebody owns. A proof walks through a program and keeps account of it.
Shares are counted in quarters.
-/

namespace Ch12

-- ANCHOR: owned
/-- A share of a place, in quarters, and the value that the place holds. -/
structure Part where
  quarters : Nat
  value : Nat

abbrev whole : Nat := 4

/-- What somebody owns: a part of some places, and nothing of the others. -/
abbrev Owned := Nat → Option Part

def nothing : Owned := fun _ => none

def only (place : Nat) (part : Part) : Owned :=
  fun p => if p = place then some part else none
-- ANCHOR_END: owned

-- ANCHOR: join
/-- Two parts of one place can belong to two owners if they agree about the value, and if
together they are no more than the whole. -/
def Compatible : Option Part → Option Part → Prop
  | some a, some b =>
    a.value = b.value ∧ 0 < a.quarters ∧ 0 < b.quarters ∧ a.quarters + b.quarters ≤ whole
  | _, _ => True

def joinParts : Option Part → Option Part → Option Part
  | some a, some b => some ⟨a.quarters + b.quarters, a.value⟩
  | some a, none => some a
  | none, b => b

def Beside (mine yours : Owned) : Prop := ∀ p, Compatible (mine p) (yours p)

def join (mine yours : Owned) : Owned := fun p => joinParts (mine p) (yours p)
-- ANCHOR_END: join

theorem beside_comm {a b : Owned} (h : Beside a b) : Beside b a := by
  intro p
  have := h p
  revert this
  cases a p <;> cases b p <;> simp [Compatible]
  omega

theorem join_comm {a b : Owned} (h : Beside a b) : join a b = join b a := by
  funext p
  have := h p
  revert this
  simp only [join]
  cases a p <;> cases b p <;> simp [Compatible, joinParts]
  omega

theorem join_assoc (a b c : Owned) : join (join a b) c = join a (join b c) := by
  funext p
  simp only [join]
  cases a p <;> cases b p <;> cases c p <;> simp [joinParts, Nat.add_assoc]

/-- Three owners: it does not matter which two are put together first. -/
theorem beside_assoc {a b c : Owned} :
    Beside a b ∧ Beside (join a b) c ↔ Beside b c ∧ Beside a (join b c) := by
  simp only [Beside, ← forall_and]
  refine forall_congr' fun p => ?_
  simp only [join]
  cases a p <;> cases b p <;> cases c p <;> simp [Compatible, joinParts]
  omega

theorem beside_nothing (a : Owned) : Beside a nothing := by
  intro p
  cases h : a p <;> simp [Compatible, nothing]

theorem join_nothing (a : Owned) : join a nothing = a := by
  funext p
  simp only [join, nothing]
  cases a p <;> simp [joinParts]

-- ANCHOR: assertion
abbrev Assertion := Owned → Prop

/-- I own this share of the place, and the place holds this value. -/
def points (quarters place value : Nat) : Assertion :=
  fun mine => 0 < quarters ∧ mine = only place ⟨quarters, value⟩

/-- Both, and separately. -/
def sep (P Q : Assertion) : Assertion :=
  fun mine => ∃ a b, Beside a b ∧ mine = join a b ∧ P a ∧ Q b

/-- A fact, which owns nothing. -/
def fact (φ : Prop) : Assertion := fun mine => φ ∧ mine = nothing

/-- Whoever owns `P` can trade it for `Q`. -/
def Entails (P Q : Assertion) : Prop := ∀ mine, P mine → Q mine
-- ANCHOR_END: assertion

@[inherit_doc] infixr:35 " ∗ " => sep
@[inherit_doc] infix:25 " ⊢ₛ " => Entails

theorem itself {P : Assertion} : P ⊢ₛ P := fun _ h => h

theorem comm {P Q : Assertion} : P ∗ Q ⊢ₛ Q ∗ P := by
  rintro _ ⟨a, b, beside, rfl, p, q⟩
  exact ⟨b, a, beside_comm beside, join_comm beside, q, p⟩

theorem assoc {P Q R : Assertion} : (P ∗ Q) ∗ R ⊢ₛ P ∗ Q ∗ R := by
  rintro _ ⟨_, c, abc, rfl, ⟨a, b, ab, rfl, p, q⟩, r⟩
  have ⟨bc, a_bc⟩ := beside_assoc.mp ⟨ab, abc⟩
  exact ⟨a, join b c, a_bc, join_assoc a b c, p, b, c, bc, rfl, q, r⟩

theorem assoc' {P Q R : Assertion} : P ∗ Q ∗ R ⊢ₛ (P ∗ Q) ∗ R := by
  rintro _ ⟨a, _, abc, rfl, p, b, c, bc, rfl, q, r⟩
  have ⟨ab, ab_c⟩ := beside_assoc.mpr ⟨bc, abc⟩
  exact ⟨join a b, c, ab_c, (join_assoc a b c).symm, ⟨a, b, ab, rfl, p, q⟩, r⟩

theorem mono {P P' Q Q' : Assertion} (left : P ⊢ₛ P') (right : Q ⊢ₛ Q') :
    P ∗ Q ⊢ₛ P' ∗ Q' := by
  rintro _ ⟨a, b, beside, rfl, p, q⟩
  exact ⟨a, b, beside, rfl, left a p, right b q⟩

theorem add_fact {P : Assertion} {φ : Prop} (h : φ) : P ⊢ₛ P ∗ fact φ :=
  fun mine p => ⟨mine, nothing, beside_nothing mine, (join_nothing mine).symm, p, h, rfl⟩

-- ANCHOR: exclusive
theorem not_twice (place v w : Nat) (mine : Owned) :
    ¬ (points whole place v ∗ points whole place w) mine := by
  rintro ⟨a, b, beside, _, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have := beside place
  simp [Compatible, only, whole] at this

theorem different (p q v w : Nat) (mine : Owned)
    (h : (points whole p v ∗ points whole q w) mine) : p ≠ q := by
  rintro rfl
  exact not_twice p v w mine h
-- ANCHOR_END: exclusive

-- ANCHOR: cut
theorem split_share (q r place v : Nat) (hq : 0 < q) (hr : 0 < r) (le : q + r ≤ whole) :
    points (q + r) place v ⊢ₛ points q place v ∗ points r place v := by
-- ANCHOR_END: cut
  rintro _ ⟨_, rfl⟩
  refine ⟨only place ⟨q, v⟩, only place ⟨r, v⟩, ?_, ?_, ⟨hq, rfl⟩, ⟨hr, rfl⟩⟩
  · intro p
    by_cases here : p = place <;> simp [only, here, Compatible]
    omega
  · funext p
    by_cases here : p = place <;> simp [only, join, joinParts, here]

theorem shares_agree (q r place v w : Nat) (mine : Owned)
    (h : (points q place v ∗ points r place w) mine) : v = w := by
  obtain ⟨a, b, beside, _, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := h
  have := beside place
  simp [Compatible, only] at this
  omega

-- ANCHOR: program
/-- What remains to be done. A place that does not exist cannot be used. -/
inductive Program where
  | done (result : Nat)
  | load (place : Nat) (next : Nat → Program)
  | store (place value : Nat) (next : Program)

abbrev Memory := Nat → Option Nat

def Program.run : Program → Memory → Option (Nat × Memory)
  | done result, memory => some (result, memory)
  | load place next, memory =>
    match memory place with
    | some value => (next value).run memory
    | none => none
  | store place value next, memory =>
    match memory place with
    | some _ => next.run fun p => if p = place then some value else memory p
    | none => none
-- ANCHOR_END: program

-- ANCHOR: triple
/-- The memory is as the owners say. -/
def Describes (all : Owned) (memory : Memory) : Prop :=
  ∀ place part, all place = some part → memory place = some part.value

/-- Whoever owns `P` can run the program, and owns `Q` of the result afterwards. `rest` is
what others own at the same time, whoever they are. -/
def Triple (P : Assertion) (program : Program) (Q : Nat → Assertion) : Prop :=
  ∀ mine rest memory, P mine → Beside mine rest → Describes (join mine rest) memory →
    ∃ result after mine', program.run memory = some (result, after)
      ∧ Q result mine' ∧ Beside mine' rest ∧ Describes (join mine' rest) after
-- ANCHOR_END: triple

-- ANCHOR: frame
theorem frame {P : Assertion} {program : Program} {Q : Nat → Assertion} (R : Assertion)
    (proved : Triple P program Q) :
    Triple (P ∗ R) program (fun result => Q result ∗ R) := by
  rintro _ rest memory ⟨mine, framed, apart, rfl, p, r⟩ beside describes
  have ⟨apart', beside'⟩ := beside_assoc.mp ⟨apart, beside⟩
  rw [join_assoc] at describes
  have ⟨result, after, mine', ran, q, next_to, now⟩ :=
    proved mine (join framed rest) memory p beside' describes
  have ⟨next_to', beside''⟩ := beside_assoc.mpr ⟨apart', next_to⟩
  exact ⟨result, after, join mine' framed, ran, ⟨mine', framed, next_to', rfl, q, r⟩,
    beside'', by rwa [join_assoc]⟩
-- ANCHOR_END: frame

-- ANCHOR: steps
theorem trading {P P' : Assertion} {program : Program} {Q : Nat → Assertion}
    (trade : P ⊢ₛ P') (rest_of : Triple P' program Q) : Triple P program Q :=
  fun mine rest memory p => rest_of mine rest memory (trade mine p)

theorem returning {P : Assertion} {Q : Nat → Assertion} {result : Nat}
    (trade : P ⊢ₛ Q result) : Triple P (.done result) Q :=
  fun mine _ memory p beside describes =>
    ⟨result, memory, mine, rfl, trade mine p, beside, describes⟩

/-- Any share of a place can be read. -/
theorem loading {R : Assertion} {quarters place value : Nat} {next : Nat → Program}
    {Q : Nat → Assertion}
    (rest_of : Triple (points quarters place value ∗ R) (next value) Q) :
    Triple (points quarters place value ∗ R) (.load place next) Q := by
-- ANCHOR_END: steps
  intro mine rest memory p beside describes
  have holds : memory place = some value := by
    obtain ⟨a, b, _, rfl, ⟨_, rfl⟩, _⟩ := p
    have here := describes place
    simp only [join, only, ite_true] at here
    cases hb : b place <;> cases hr : rest place <;> simp_all [joinParts]
  have ⟨result, after, mine', ran, done⟩ := rest_of mine rest memory p beside describes
  exact ⟨result, after, mine', by simp [Program.run, holds, ran], done⟩

-- ANCHOR: storing
/-- Only the whole of a place can be written. -/
theorem storing {R : Assertion} {place old new : Nat} {next : Program} {Q : Nat → Assertion}
    (rest_of : Triple (points whole place new ∗ R) next Q) :
    Triple (points whole place old ∗ R) (.store place new next) Q := by
-- ANCHOR_END: storing
  rintro _ rest memory ⟨a, b, apart, rfl, ⟨_, rfl⟩, r⟩ beside describes
  have not_b : b place = none := by
    have := apart place
    cases h : b place <;> simp_all [Compatible, only, whole]
    omega
  have not_rest : rest place = none := by
    have := beside place
    cases h : rest place <;> simp_all [Compatible, only, join, joinParts, whole]
    omega
  have holds : memory place = some old := by
    have here := describes place
    simp [join, only, not_b, not_rest, joinParts] at here
    exact here
  have ⟨result, after, mine', ran, done⟩ := rest_of
    (join (only place ⟨whole, new⟩) b) rest (fun p => if p = place then some new else memory p)
    ⟨_, b, fun p => by
      by_cases h : p = place
      · subst h; simp [not_b, Compatible, only]
      · have := apart p; simpa [only, h] using this, rfl, ⟨by simp, rfl⟩, r⟩
    (fun p => by
      by_cases h : p = place
      · subst h; simp [not_rest, Compatible]
      · have := beside p; simpa [only, h, join] using this)
    (fun p part own => by
      by_cases h : p = place
      · subst h; simp [join, only, not_b, not_rest, joinParts] at own; simp [← own]
      · have := describes p part; simp_all [only, join])
  exact ⟨result, after, mine', by simp [Program.run, holds, ran], done⟩

end Ch12
