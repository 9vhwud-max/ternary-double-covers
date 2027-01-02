import Ternary.LantanaCloseCost

/-! An exact factorization using the sum rather than the product of the row widths. -/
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

theorem exact_fee (c g : Nat) (u : List Nat) :
    LantanaBound.factor c u g =
    places u * c^(g*LantanaBound.power u*u.sum) := by
  induction u generalizing g with
  | nil => simp [LantanaBound.factor,places]
  | cons q u ih =>
    rw [LantanaBound.factor,LantanaBound.power,places,List.sum_cons,ih]
    exact split_fee _ _ _ _ _ _

end Ternary.LantanaDigits
