import Ternary.ReedtailRows

/-! Tracking row lengths up to the third moment. -/
namespace Ternary.Reedtail
open Cycle Lift
set_option maxHeartbeats 6350000
set_option maxRecDepth 6356

variable {d : Nat}

/-- Four moments of row lengths, using only nonempty rows at degree zero. -/
def mom (k : Nat) (W : Rows d) : Nat :=
  (W.map fun L => if L.isEmpty then 0 else L.length ^ k).sum

theorem mom_add (k : Nat) (A B : Rows d) :
    mom k (A++B) = mom k A + mom k B := by
  simp [mom]

theorem mom_cons (k : Nat) (L : List (Box d)) (W : Rows d) :
    mom k (L::W) = mom k [L] + mom k W := by
  exact mom_add k [L] W

theorem step_mom (L : List (Box d)) :
    mom 0 (splitRow L) ≤ 2*mom 0 [L] ∧
    mom 1 (splitRow L) = 2*mom 1 [L] ∧
    mom 2 (splitRow L) = 2*mom 2 [L]+2*mom 0 [L] ∧
    mom 3 (splitRow L) = 2*mom 3 [L]+6*mom 1 [L] := by
  cases L with
  | nil => simp [splitRow,mom]
  | cons a t =>
    cases t with
    | nil => exact of_decide_eq_true rfl
    | cons b l =>
      simp [mom,splitRow,front]
      grind

theorem all_mom (W : Rows d) :
    mom 0 (W.flatMap splitRow) ≤ 2*mom 0 W ∧
    mom 1 (W.flatMap splitRow) = 2*mom 1 W ∧
    mom 2 (W.flatMap splitRow) = 2*mom 2 W+2*mom 0 W ∧
    mom 3 (W.flatMap splitRow) = 2*mom 3 W+6*mom 1 W := by
  induction W with
  | nil => simp [mom]
  | cons a W ih =>
    have e := step_mom a
    simp only [List.flatMap_cons, mom_add, mom_cons _ a W]
    omega

end Ternary.Reedtail
