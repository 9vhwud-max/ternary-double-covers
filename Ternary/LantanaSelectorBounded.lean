import Ternary.LantanaSelectorLarger

/-! Every successful binary schedule has an elementary coefficient. -/
namespace Ternary.LantanaSelector
open Cycle Lift
set_option maxHeartbeats 19990000
set_option maxRecDepth 19996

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
open LantanaShapes

theorem bounded {u : List Nat} (e : enough 2 u 1 0) :
    KolkwitziaBlend.Rule (u.length+1) (LantanaBound.power u)
      (LantanaShapes.budget 2 (LantanaBound.power u)) :=
  larger (LantanaLadder.binary e) (initial_fee (by decide) e)

end Ternary.LantanaSelector
