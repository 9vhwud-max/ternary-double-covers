import Ternary.LantanaRatioSize

/-! Choose the odd widths from the inside out. -/
namespace Ternary.LantanaRatio
open Cycle Lift
set_option maxHeartbeats 19890000
set_option maxRecDepth 19896

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign

def plan (c : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => oddWidth (loadAt c n)::plan c n

theorem plan_length (c n : Nat) : (plan c n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [plan,List.length_cons,ih]

theorem plan_gate (hc : 2≤c) (n : Nat) : Gate c (plan c n) (ratio c n) := by
  induction n with
  | zero => exact initial c
  | succ n ih =>
    rw [plan,ratio]
    exact LantanaDesign.prepend ih (load_large hc n) (by rw [plan_length]; rfl)

end Ternary.LantanaRatio
