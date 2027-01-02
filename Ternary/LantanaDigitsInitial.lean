import Ternary.LantanaDigitsLedger

/-! Remove the initial group size in the single-label rule. -/
namespace Ternary.LantanaDigits
open Cycle Lift
set_option maxHeartbeats 20020000
set_option maxRecDepth 20026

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

theorem initial_exact (c : Nat) (u : List Nat) :
    LantanaBound.factor c u 1 = places u*c^(LantanaBound.power u*u.sum) := by
  rw [exact_fee,Nat.one_mul]

end Ternary.LantanaDigits
