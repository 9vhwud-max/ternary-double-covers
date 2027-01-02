import Ternary.LantanaOrderThree

/-! The four-row test ends with a surplus of 168. -/
namespace Ternary.LantanaOrder
open Cycle Lift
set_option maxHeartbeats 20040000
set_option maxRecDepth 20046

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
open LantanaSelector
open LantanaSquare
open LantanaClose
open LantanaDigits
open LantanaTrigger

def quartet := [112225,168,7]

theorem four_ok : enough 2 quartet 1 0 := by
  apply first_width (by decide : 2≤112225)
  rw [enough,spend,costs.1]
  refine ⟨by decide,last_width (by decide) ?_⟩
  decide

theorem quartet_count :
    LantanaBound.power quartet=263953200 ∧ places quartet=1855070480289600 := by
  constructor
  · decide
  rw [quartet,places,places,costs.2.2,costs.1]
  decide

end Ternary.LantanaOrder
