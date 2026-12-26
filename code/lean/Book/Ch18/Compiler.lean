/-!
# Chapter 18 · A compiler small enough to read

Arithmetic expressions, compiled for a machine with a stack.
-/

namespace Ch18

-- ANCHOR: source
inductive Expr
  | num (n : Int)
  | var (name : String)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

abbrev Env := String → Int

def Expr.eval (env : Env) : Expr → Int
  | num n => n
  | var name => env name
  | add a b => a.eval env + b.eval env
  | sub a b => a.eval env - b.eval env
  | mul a b => a.eval env * b.eval env
-- ANCHOR_END: source

-- ANCHOR: machine
inductive Instr
  | push (n : Int)
  | load (name : String)
  | add | sub | mul

/-- One instruction. `none`: too few numbers on the stack, and the machine is stuck. -/
def step (env : Env) : Instr → List Int → Option (List Int)
  | .push n, stack => some (n :: stack)
  | .load name, stack => some (env name :: stack)
  | .add, b :: a :: stack => some ((a + b) :: stack)
  | .sub, b :: a :: stack => some ((a - b) :: stack)
  | .mul, b :: a :: stack => some ((a * b) :: stack)
  | _, _ => none

def run (env : Env) : List Instr → List Int → Option (List Int)
  | [], stack => some stack
  | i :: rest, stack => (step env i stack).bind (run env rest)
-- ANCHOR_END: machine

-- ANCHOR: compile
def compile : Expr → List Instr
  | .num n => [.push n]
  | .var name => [.load name]
  | .add a b => compile a ++ compile b ++ [.add]
  | .sub a b => compile a ++ compile b ++ [.sub]
  | .mul a b => compile a ++ compile b ++ [.mul]
-- ANCHOR_END: compile

instance : ToString Instr where
  toString
    | .push n => s!"push {n}"
    | .load name => s!"load {name}"
    | .add => "add"
    | .sub => "sub"
    | .mul => "mul"

-- ANCHOR: example
/-- `guests * share + extra` -/
def bill : Expr := .add (.mul (.var "guests") (.var "share")) (.var "extra")

/-- info: [load guests, load share, mul, load extra, add] -/
#guard_msgs in
#eval IO.println (compile bill)
-- ANCHOR_END: example

-- ANCHOR: append
theorem run_append (env : Env) (first second : List Instr) (stack : List Int) :
    run env (first ++ second) stack = (run env first stack).bind (run env second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, run]
    cases step env i stack with
    | none => rfl
    | some next => exact ih next
-- ANCHOR_END: append

-- ANCHOR: first_try
/--
case sub
env : Env
a b : Expr
iha : run env (compile a) [] = some [Expr.eval env a]
ihb : run env (compile b) [] = some [Expr.eval env b]
⊢ (run env (compile b) [Expr.eval env a]).bind (run env [Instr.sub])
    = some [Expr.eval env a - Expr.eval env b]
-/
#guard_msgs (whitespace := lax, substring := true) in
theorem first_try (env : Env) (e : Expr) :
    run env (compile e) [] = some [e.eval env] := by
  induction e with
  | num | var => rfl
  | _ a b iha ihb => simp [compile, run_append, iha, Expr.eval]
-- ANCHOR_END: first_try

-- ANCHOR: correct
theorem compile_correct (env : Env) (e : Expr) (stack : List Int) :
    run env (compile e) stack = some (e.eval env :: stack) := by
  induction e generalizing stack with
  | num n => rfl
  | var name => rfl
  | _ a b iha ihb => simp [compile, run_append, iha, ihb, run, step, Expr.eval]
-- ANCHOR_END: correct

-- ANCHOR: program
theorem prints_the_value (env : Env) (e : Expr) :
    run env (compile e) [] = some [e.eval env] :=
  compile_correct env e []
-- ANCHOR_END: program

end Ch18
