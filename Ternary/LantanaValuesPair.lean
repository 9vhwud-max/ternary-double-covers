import Ternary.LantanaValuesMinimum

/-! The position-pair factor is at most the square of the width. -/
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

theorem pair_le (q : Nat) : FreesiaScale.cost q≤q^2 := by
  have h := FreesiaScale.cost_eq q
  omega

end Ternary.LantanaValues
