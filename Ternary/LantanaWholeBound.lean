import Ternary.LantanaWholePotential

/-! Iterate the squaring bound starting with two times the fourth palette power. -/
namespace Ternary.LantanaWhole
open Cycle Lift
set_option maxHeartbeats 19930000
set_option maxRecDepth 19936

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain

theorem potential_bound (c n : Nat) (hc : 2≤c) : potential c n≤(2*c^4)^(2^n) := by
  induction n with
  | zero => simp [potential,ratio]
  | succ n ih =>
    rw [Nat.pow_succ 2 n,Nat.pow_mul]
    exact Nat.le_trans (potential_step c n hc) (Nat.pow_le_pow_left ih 2)

end Ternary.LantanaWhole
