import Init

/-! Common model of the ternary cube. A list counts occurrences, not distinct boxes. -/
namespace Ternary

/-- A length-indexed word, head first. -/
def Word (α : Type) : Nat → Type
  | 0 => Unit
  | n+1 => α × Word α n

/-- All six nonempty proper subsets of the three-element alphabet. -/
inductive Side where
  | one (v : Fin 3)
  | omitOne (v : Fin 3)
  deriving DecidableEq, Repr

abbrev Point := Word (Fin 3)
abbrev Box := Word Side

def Side.hit (s : Side) (x : Fin 3) : Nat :=
  match s with
  | .one v => if x = v then 1 else 0
  | .omitOne v => if x = v then 0 else 1

def hit : {d : Nat} → Box d → Point d → Nat
  | 0, _, _ => 1
  | _+1, b, x => b.1.hit x.1 * hit b.2 x.2

def tally {d : Nat} (L : List (Box d)) (x : Point d) : Nat :=
  (L.map fun b => hit b x).sum

def Double {d : Nat} (L : List (Box d)) : Prop := ∀ x, tally L x = 2

end Ternary
