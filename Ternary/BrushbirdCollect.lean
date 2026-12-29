import Ternary.CatbirdSum

/-! Accumulating the disjoint starred subtrees supplied by the letter restrictions. -/
namespace Ternary.Brushbird
open Lower Chart
set_option maxHeartbeats 3480000
set_option maxRecDepth 4096

open Greylag Cisticola
variable {a d : Nat} {A : List (Box d)} {L : List (Box (d+1))}
variable {i : Fin (d+1)}
open Hawkfinch
variable {b k s : Nat}
/-- Count at the first star, ignoring branches still on letters after k cuts. -/
def collect (a : Nat) : (k : Nat) → {r : Nat} → Schedule r → List (Box r) → Nat
  | 0, _, _, _ => 0
  | _+1, 0, _, _ => 0
  | k+1, _+1, .step j next, B =>
      let c := fun v => collect a k (next (some v)) (takeCut B j (some v))
      c 0+c 1+c 2+visits a (next none) (takeCut B j none)

def Floor (s b : Nat) := ∀ B : List (Box s), Double B → 2^s+b≤B.length

theorem collect_bound (h : Floor s b) (p : 0<a) (q : a≤b)
    {d : Nat} (T : Schedule d) {A : List (Box d)} (u : Double A) (z : d=s+k) :
    Catbird.Budget k a b d A.length (collect a k T A) := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.add_zero] at z
    subst d
    rw [collect]
    exact Catbird.enough (h _ u) q
  | succ k ih =>
    cases T with
    | done => omega
    | @step r j next =>
      have v (w : Fin 3) : Double (takeCut A j (some w)) := restrict_double u j w
      have y (w : Fin 3) := ih (next (some w)) (v w) (by omega)
      have t := Hawkfinch.square p (next none) (takeCut A j none)
      rw [collect]
      exact Catbird.combine (balance A j) (y 0) (y 1) (y 2) t

end Ternary.Brushbird
