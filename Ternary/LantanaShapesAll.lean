import Ternary.LantanaTimingStep

/-! Bound the coefficient of every admissible schedule by its degree. -/
namespace Ternary.LantanaShapes
open Cycle Lift
set_option maxHeartbeats 19980000
set_option maxRecDepth 19986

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
open LantanaTiming

theorem all_fees {u : List Nat} (hc : 0<c) (e : enough c u g s) :
    LantanaBound.factor c u g ≤
    (LantanaBound.power u)^2 * c^(g*(LantanaBound.power u)^2) := by
  induction u generalizing g s with
  | nil =>
    rw [LantanaBound.factor,LantanaBound.power]
    exact Nat.mul_pos (by decide) (Nat.pow_pos hc)
  | cons q u ih =>
    have h := LantanaBound.next e
    rw [LantanaBound.factor,LantanaBound.power]
    exact step_fee hc h.1 (min_power h.2) (ih h.2)

end Ternary.LantanaShapes
