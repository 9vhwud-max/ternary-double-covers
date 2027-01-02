import Ternary.LantanaRootsOrders

/-! A three-row rule with order 1452 and a fully explicit coefficient. -/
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

abbrev cost3 := recorded 108900 184404

theorem rule3 : KolkwitziaBlend.Rule 3 1452 cost3 :=
  LantanaRoots.explicit (a:=184404) (b:=108900) three_ok trio_count rfl (by decide : 1452*trio.sum=184404)

end Ternary.LantanaAbsolute
