import Ternary.LantanaShapesAll

/-! At one initial label the bound involves no index count. -/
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

def budget (c n : Nat) := n^2*c^(n^2)

theorem initial_fee {u : List Nat} (hc : 0<c) (e : enough c u 1 0) :
    LantanaBound.factor c u 1 ≤ budget c (LantanaBound.power u) := by
  have a := all_fees hc e
  rw [Nat.one_mul] at a
  exact a

end Ternary.LantanaShapes
