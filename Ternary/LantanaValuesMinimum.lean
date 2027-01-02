import Ternary.LantanaSignalDegree

/-! A legal schedule has degree at least two. -/
namespace Ternary.LantanaValues
open Cycle Lift
set_option maxHeartbeats 19950000
set_option maxRecDepth 19956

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

theorem min_power {u : List Nat} (e : enough c u g s) : 2≤LantanaBound.power u := by
  cases u with
  | nil => exact Nat.le_refl _
  | cons q u =>
    have h := LantanaBound.next e
    rw [LantanaBound.power]
    exact Nat.le_trans h.1 (Nat.le_mul_of_pos_right _ (power_pos h.2))

end Ternary.LantanaValues
