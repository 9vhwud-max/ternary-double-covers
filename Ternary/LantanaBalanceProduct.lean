import Ternary.LantanaValuesPair

/-! For two legal widths their sum is at most their product. -/
namespace Ternary.LantanaBalance
open Cycle Lift
set_option maxHeartbeats 19960000
set_option maxRecDepth 19966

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

theorem product_lower (hq : 2≤q) (hn : 2≤n) : q+n≤q*n := by
  have h := Nat.mul_le_mul hq hn
  have a := Nat.mul_le_mul_left q hn
  have b := Nat.mul_le_mul_right n hq
  omega

end Ternary.LantanaBalance
