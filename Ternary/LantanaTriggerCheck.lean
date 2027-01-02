import Ternary.LantanaTriggerFirst

/-! Factor the arithmetic verification of one terminal step. -/
namespace Ternary.LantanaTrigger
open Cycle Lift
set_option maxHeartbeats 20030000
set_option maxRecDepth 20036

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

theorem last_width (hq : 2≤q) (e : g*c^2+FreesiaScale.cost q*s<g*q) :
    enough c [q] g s := by
  rw [enough,enough,spend]
  exact ⟨hq,e⟩

theorem costs : FreesiaScale.cost 168=14028 ∧ FreesiaScale.cost 121=7260 ∧
    FreesiaScale.cost 112225=6297169200 := by
  have a := FreesiaScale.cost_eq 168
  have b := FreesiaScale.cost_eq 121
  have e := FreesiaScale.cost_eq 112225
  omega

end Ternary.LantanaTrigger
