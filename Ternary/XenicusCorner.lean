import Ternary.TreepipitNumbers
import Ternary.JointNine
import Ternary.WrenCross

/-! Reading point and line counts at the all-star corner. -/
namespace Ternary.Xenicus
open Lower Chart
set_option maxHeartbeats 5560000
set_option maxRecDepth 5566

open Meadowlark Copperbird
open Joint hiding row
open Sora Myrtle Hazel
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}

/-- The full window: all coordinates carry stars. -/
def corner : (r : Nat) → Window r
  | 0 => ()
  | r+1 => (none,corner r)

theorem whole (x : Box d) : vol (corner d) x=2^pairs x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change overlap none x.1 * vol (corner d) x.2 = _
    rw [pairs,ih]
    simp only [show ∀ s, overlap none s=1+isPair s from side_mass]
    cases x.1 <;> simp [isPair,Nat.pow_succ,Nat.mul_comm]

theorem first_pow (k : Nat) :
    (2^k=1 ↔ k=0) ∧ (2^k=2 ↔ k=1) := by
  match k with
  | 0 | 1 => decide
  | r+2 =>
    have := Nat.two_pow_pos r
    rw [Nat.pow_add]
    omega

theorem point_count (L : List (Box d)) : (units L (corner d)).length=C L 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [units, C, total_cons, List.filter_cons, decide_eq_true_eq,
      whole, (first_pow _).1] at ih ⊢
    split <;> simp [ih,Nat.add_comm]

theorem line_count (L : List (Box d)) (i : Fin d) :
    (edges L (corner d) i).length=Xi L i := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [edges, Xi, total_cons, List.filter_cons, decide_eq_true_eq,
      whole, (first_pow _).2] at ih ⊢
    have u : isPair (axis x i)≤1 := by cases axis x i <;> simp [isPair]
    split
    · rw [List.length_cons,ih]
      split <;> omega
    rw [ih]; split <;> omega

theorem point_even (h : StarLit L) : C L 0 % 2=0 := by
  rw [← point_count]
  exact section_even h _

end Ternary.Xenicus
