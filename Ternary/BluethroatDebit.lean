import Ternary.BluethroatTax

/-! Strict accounting charges only actual overruns. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

/-- Only charge groups actually above their linear budget. -/
def debit (C : List (Box d)) :=
  if 2^d*C.length<CometCore.weight C then 4*C.length-tax C.length else 0

theorem signed (a : Admissible A) (p : Twice A) :
    28*CometCore.weight A≤2^d*(28*A.length+debit A) := by
  have t := charge a p
  unfold debit;split
  · next v =>
    have b : tax A.length≤4*A.length := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
      rw [Nat.mul_assoc,Nat.mul_comm A.length]
      rw [Nat.mul_assoc 32,Nat.mul_comm A.length] at t;omega
    rw [Nat.mul_comm (2^d)]
    have g : 32*A.length=28*A.length+(4*A.length-tax A.length)+tax A.length := by omega
    rw [g,Nat.add_mul] at t
    omega
  rw [Nat.add_zero,Nat.mul_left_comm];omega

theorem strict {V : List (List (Box d))} (h : Mixed V.flatten M) (g : Solid V)
    (x : V.flatten≠[]) (a : ∀ C∈V, Admissible C) :
    28*2^d<28*(V.flatten.length+M.length)+total V debit := by
  refine Wheatear.strict_charge h g x (by decide)
    (fun C m => signed (a C m) (all_twice h g m)) ?_
  intro C m k
  rcases a C m with t|t
  · exact t
  rw [Nat.mul_add,Nat.mul_left_comm] at k
  exact Wheatear.equality_panel (all_twice h g m) t (by omega)

end Ternary.Bluethroat
