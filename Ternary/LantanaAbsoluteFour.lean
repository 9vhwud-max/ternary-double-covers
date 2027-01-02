import Ternary.LantanaAbsoluteThree

/-! The same conclusion at depth four with the three chosen widths. -/
namespace Ternary.LantanaAbsolute
open Cycle Lift
set_option maxHeartbeats 20060000
set_option maxRecDepth 20066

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
open LantanaRoots

abbrev cost4 := recorded 1855070480289600 29668339680000

theorem rule4 : KolkwitziaBlend.Rule 4 263953200 cost4 :=
  LantanaRoots.explicit (a:=29668339680000) (b:=1855070480289600) four_ok quartet_count rfl
    (by decide : 263953200*quartet.sum=29668339680000)

end Ternary.LantanaAbsolute
