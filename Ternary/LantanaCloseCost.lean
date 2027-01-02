import Ternary.LantanaCloseWidth

/-! Multiply the forward-pair factors independently of the palette. -/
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

theorem split_fee (c q g n t p : Nat) :
    FreesiaScale.cost q *
      (LantanaRecord.tax c g q ^ n * (p*c^(g*q*n*t))) =
    (FreesiaScale.cost q * p)*c^(g*(q*n)*(q+t)) := by
  unfold LantanaRecord.tax
  rw [←Nat.pow_mul c,←Nat.pow_mul c,←split_exp,Nat.pow_add]
  ac_rfl

end Ternary.LantanaClose
