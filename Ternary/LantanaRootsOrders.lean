import Ternary.LantanaRootsCoefficient

/-! Evaluate the switch powers independently of those coefficients. -/
namespace Ternary.LantanaRoots
open Cycle Lift
set_option maxHeartbeats 20050000
set_option maxRecDepth 20056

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
open LantanaOrder

theorem orders : 3*1452=4356 ∧ 4*263953200=1055812800 := by decide

theorem weights : FreesiaIndex.weight 3=24 ∧ FreesiaIndex.weight 4=56 := by decide

end Ternary.LantanaRoots
