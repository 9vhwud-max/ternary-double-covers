import Ternary.LantanaDigitsInitial

/-! The largest width is multiplied by zero initial allowance in the pair term. -/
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

theorem first_width {u : List Nat} (hq : 2≤q)
    (h : enough c u q (c^(2*(u.length+1)))) : enough c (q::u) 1 0 := by
  rw [enough,spend,Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.one_mul]
  exact ⟨hq,h⟩

end Ternary.LantanaTrigger
