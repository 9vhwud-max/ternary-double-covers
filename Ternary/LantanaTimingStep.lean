import Ternary.LantanaTimingMerge

/-! An explicit one-step coefficient bound. -/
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

theorem step_fee (hc : 0<c) (hq : 2≤q) (hn : 2≤n) {F : Nat}
    (h : F≤n^2*c^(g*q*n^2)) :
    FreesiaScale.cost q * (LantanaRecord.tax c g q ^ n * F) ≤
      (q*n)^2 * c^(g*(q*n)^2) := by
  exact calc
    _ ≤ q^2*(LantanaRecord.tax c g q ^ n * (n^2*c^(g*q*n^2))) :=
      Nat.mul_le_mul (pair_le q) (Nat.mul_le_mul_left _ h)
    _ = (q*n)^2*(LantanaRecord.tax c g q ^ n * c^(g*q*n^2)) := by
      rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (LantanaTiming.merge hc hq hn _)

end Ternary.LantanaTiming
