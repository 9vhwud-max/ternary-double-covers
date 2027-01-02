import Ternary.LantanaDesignPrepend

/-! Recursively compute the threshold and certify its positivity. -/
namespace Ternary.LantanaRatio
open Cycle Lift
set_option maxHeartbeats 19890000
set_option maxRecDepth 19896

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign

def ratio (c : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => oddWidth (ratio c n * c^(2*(n+1))) * ratio c n

def loadAt (c n : Nat) := ratio c n * c^(2*(n+1))

theorem ratio_pos (c n : Nat) : 0<ratio c n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [ratio]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem load_large (hc : 2≤c) (n : Nat) : 2≤loadAt c n := by
  have e := Nat.pow_le_pow_right (by omega : 0<c) (by omega : 1≤2*(n+1))
  rw [Nat.pow_one] at e
  exact Nat.le_trans (Nat.le_trans hc e) (Nat.le_mul_of_pos_left _ (ratio_pos c n))

end Ternary.LantanaRatio
