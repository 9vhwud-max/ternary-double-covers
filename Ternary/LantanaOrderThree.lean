import Ternary.LantanaTriggerCheck

/-! Two spare signatures suffice with widths 121 and 6. -/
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

def trio := [121,6]

theorem three_ok : enough 2 trio 1 0 := by
  apply first_width (by decide : 2≤121)
  apply last_width (by decide : 2≤6)
  decide

theorem trio_count : LantanaBound.power trio=1452 ∧ places trio=108900 := by
  constructor
  · decide
  rw [trio,places,costs.2.1]
  decide

end Ternary.LantanaOrder
