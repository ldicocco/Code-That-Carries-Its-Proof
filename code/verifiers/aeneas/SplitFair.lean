import Aeneas
import Till
import Bill

/-!
# Chapter 17 · The theorem of Chapter 1, about the Rust function

`Till.lean` is what Aeneas made of `till/src/lib.rs`. `Bill` is Chapter 1's own file,
`code/lean/Book/Ch01/Split.lean`. `check.sh` compiles it with Aeneas's version of Lean.
-/

open Aeneas Aeneas.Std Result ControlFlow Ch01

namespace till

-- ANCHOR: due
/-- What the guest in place `k` pays. -/
def due (total guests k : Nat) : Nat :=
  total / guests + if k < total % guests then 1 else 0

theorem split_eq (total guests : Nat) (some_guest : 0 < guests) :
    split total guests = (List.range guests).map (due total guests) := by
  have extra_lt := Nat.mod_lt total some_guest
  apply List.ext_getElem
  · simp [split]; omega
  · intro k h1 h2
    simp only [split, List.getElem_append, List.getElem_replicate, List.length_replicate,
      List.getElem_map, List.getElem_range, due]
    split <;> simp_all
-- ANCHOR_END: due

-- ANCHOR: loop
/-- The places below `i` hold what is due there. -/
def Paid (total guests : Nat) (shares : Slice U32) (i : Nat) : Prop :=
  ∀ k, (_ : k < shares.length) → k < i → (shares.val[k]).val = due total guests k

theorem loop_spec (total : U32) (guests : Nat) (share extra : U32) (shares : Slice U32)
    (long : shares.length = guests) (few : guests ≤ U32.max)
    (share_eq : share.val = total.val / guests)
    (extra_eq : extra.val = total.val % guests) :
    split_into_loop shares share extra 0#usize ⦃ out =>
      out.length = guests ∧ Paid total guests out guests ⦄ := by
  unfold split_into_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => guests - i.val)
    (inv := fun (now, i) =>
      now.length = guests ∧ i.val ≤ guests ∧ Paid total guests now i.val)
  -- ANCHOR_END: loop
  · rintro ⟨now, i⟩ ⟨long, le, paid⟩
    unfold split_into_loop.body
    step*
    have i2_val : i2.val = i.val := by
      rw [i2_post]
      exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    -- A cent is left over only if there are two guests or more.
    have room : i.val < extra.val → share.val + 1 ≤ U32.max := by
      intro _
      have back := Nat.div_add_mod total.val guests
      have : total.val / guests ≤ guests * (total.val / guests) :=
        Nat.le_mul_of_pos_left _ (by scalar_tac)
      scalar_tac
    have pays : (if i2 < extra then share + 1#u32 else ok share)
        ⦃ s => s.val = due total guests i.val ⦄ := by
      split
      · step
        simp only [due]; scalar_tac
      · simp only [WP.spec_ok, due]
        rw [ite_eq_right (by scalar_tac)]; scalar_tac
    step with pays as ⟨share1, share1_val⟩
    step as ⟨s, s_eq⟩
    step as ⟨i3, i3_val⟩
    subst s_eq
    refine ⟨by simpa using long, by scalar_tac, ?_, by scalar_tac⟩
    intro k hk small
    by_cases here : k = i.val
    · subst here; simp [share1_val]
    · have := paid k (by simpa using hk) (by omega)
      simp [Slice.set, Slice.setAtNat, Ne.symm here, this]
  · exact ⟨long, by simp, by intro k _ h; simp at h⟩

-- ANCHOR: spec
/-- The numbers in a slice. -/
def cents (shares : Slice U32) : List Nat := shares.val.map (·.val)

/-- The Rust function computes what the function of Chapter 1 computes. -/
theorem split_into_spec (total : U32) (shares : Slice U32)
    (some_guest : 0 < shares.length) (few : shares.length ≤ U32.max) :
    split_into total shares ⦃ out => cents out = split total shares.length ⦄ := by
  -- ANCHOR_END: spec
  have guests_val : (UScalar.cast UScalarTy.U32 shares.len).val = shares.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; simp
  unfold split_into
  step*
  subst guests_post
  rw [guests_val] at share_post extra_post
  apply WP.spec_mono
    (loop_spec total shares.length share extra shares rfl few share_post extra_post)
  rintro out ⟨long, paid⟩
  rw [split_eq _ _ some_guest]
  apply List.ext_getElem
  · simpa [cents] using long
  · intro k h1 h2
    have := paid k (by simpa [cents] using h1) (by simpa using h2)
    simpa [cents] using this

-- ANCHOR: fair
/-- The theorem of Chapter 1, now about the Rust function. -/
theorem split_into_fair (total : U32) (shares : Slice U32)
    (some_guest : 0 < shares.length) (few : shares.length ≤ U32.max) :
    split_into total shares ⦃ out => Fair total shares.length (cents out) ⦄ := by
  apply WP.spec_mono (split_into_spec total shares some_guest few)
  rintro out same
  rw [same]
  exact split_fair total shares.length some_guest

/-- info: 'till.split_into_fair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_into_fair
-- ANCHOR_END: fair

end till
