import Ternary.LantanaBalanceSquare

/-! Combine the new table power with the charge for the remaining rows. -/
namespace Ternary.LantanaTiming
open Cycle Lift
set_option maxHeartbeats 19970000
set_option maxRecDepth 19976

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain
open LantanaWhole
open LantanaSignal
open LantanaValues
open LantanaBalance

theorem merge (hc : 0<c) (hq : 2≤q) (hn : 2≤n) (g : Nat) :
    LantanaRecord.tax c g q ^ n * c^(g*q*n^2) ≤ c^(g*(q*n)^2) := by
  unfold LantanaRecord.tax
  rw [← Nat.pow_mul c,← Nat.pow_mul c,← Nat.pow_add]
  exact Nat.pow_le_pow_right hc (square_exp hq hn g)

end Ternary.LantanaTiming
