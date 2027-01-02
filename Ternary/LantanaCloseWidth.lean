import Ternary.LantanaSquareShort

/-! Split the table exponent into contributions indexed by the sampled widths. -/
namespace Ternary.LantanaClose
open Cycle Lift
set_option maxHeartbeats 20010000
set_option maxRecDepth 20016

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

def places : List Nat → Nat
  | [] => 1
  | q::u => FreesiaScale.cost q * places u

theorem split_exp (q g n t : Nat) :
    g*(q*q)*n+g*q*n*t=g*(q*n)*(q+t) := by
  rw [Nat.mul_add]
  ac_rfl

end Ternary.LantanaClose
