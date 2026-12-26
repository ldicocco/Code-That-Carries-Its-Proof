/-!
# Chapter 19 · A specification with a mistake in it

A small model of one rule in the grammar of Rattle's parser: how a hint such as
`#[allow(x)]` is skipped. The names are those of `specs/Hints.antt` in its repository.
-/

namespace Ch19.Hints

-- ANCHOR: tokens
inductive Token where
  /-- A word, such as `allow`. -/
  | word (text : String)
  /-- A literal in quotes, such as `'a'`. -/
  | quoted (text : String)
  | number (n : Nat)
  /-- The bracket that ends the hint. -/
  | close
  | arrow
deriving DecidableEq, Repr

open Token
-- ANCHOR_END: tokens

-- ANCHOR: spec
/-- A token and a quoted literal right behind it, which together may be something that we
do not know, like `cr".."`. -/
def atPrefix : List Token → Bool
  | _ :: quoted _ :: _ => true
  | _ => false

/-- The specification: what is left after the closing bracket. -/
def afterBracket : List Token → Option (List Token)
  | [] => none
  | token :: rest =>
    if atPrefix (token :: rest) then none
    else if token = close then some rest
    else afterBracket rest
-- ANCHOR_END: spec

-- ANCHOR: parser
/-- The parser. It counts, where the specification cuts. -/
def bracketAt (tokens : Array Token) (i : Nat) : Option Nat :=
  if h : i < tokens.size then
    let strayed := match tokens[i + 1]? with
      | some (quoted _) => true
      | _ => false
    if strayed then none
    else if tokens[i] = close then some (i + 1)
    else bracketAt tokens (i + 1)
  else none
-- ANCHOR_END: parser

-- ANCHOR: claim
theorem parser_is_right (tokens : Array Token) (i : Nat) :
    (bracketAt tokens i).map (tokens.toList.drop ·)
      = afterBracket (tokens.toList.drop i) := by
-- ANCHOR_END: claim
  unfold bracketAt
  split
  · next h =>
    have ih := parser_is_right tokens (i + 1)
    have cut : tokens.toList.drop i = tokens[i] :: tokens.toList.drop (i + 1) := by
      simp [List.drop_eq_getElem_cons, h]
    have next_is : tokens[i + 1]? = (tokens.toList.drop (i + 1)).head? := by simp
    rw [cut, afterBracket, next_is]
    cases left : tokens.toList.drop (i + 1) with
    | nil =>
      rw [left] at ih
      by_cases at_end : tokens[i] = close <;> simp_all [atPrefix]
    | cons token rest =>
      rw [left] at ih
      cases token <;> simp_all [atPrefix] <;> split <;> simp_all
  · next h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    simp [afterBracket]
termination_by tokens.size - i

-- ANCHOR: inputs
/-- `allow(x)] 1 =>` -/
def beforeNumber := [word "allow", word "x", close, number 1, arrow]

/-- `allow(x)] 'a' =>` -/
def beforeLetter := [word "allow", word "x", close, quoted "a", arrow]

example : afterBracket beforeNumber = some [number 1, arrow] := by decide
example : afterBracket beforeLetter = none := by decide
-- ANCHOR_END: inputs

-- ANCHOR: meant
/-- What everybody meant: a hint can be left out, whatever follows it. -/
def HintsAreIgnored (skip : List Token → Option (List Token)) : Prop :=
  ∀ rest, skip (word "allow" :: word "x" :: close :: rest) = some rest

theorem not_what_was_meant : ¬ HintsAreIgnored afterBracket := by
  intro claim
  exact absurd (claim [quoted "a"]) (by decide)
-- ANCHOR_END: meant

-- ANCHOR: repaired
def afterBracket' : List Token → Option (List Token)
  | [] => none
  | token :: rest =>
    if token = close then some rest
    else if atPrefix (token :: rest) then none
    else afterBracket' rest

theorem as_meant : HintsAreIgnored afterBracket' := by
  intro rest
  simp [afterBracket', atPrefix]
-- ANCHOR_END: repaired

end Ch19.Hints
