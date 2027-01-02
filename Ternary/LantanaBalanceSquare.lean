import Ternary.LantanaBalanceProduct

/-! Absorb all new table entries in the square of the new degree. -/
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

theorem square_exp (hq : 2≤q) (hn : 2≤n) (g : Nat) :
    g*(q*q)*n+g*q*n^2≤g*(q*n)^2 := by
  exact calc
    _ = g*q*n*(q+n) := by rw [Nat.mul_add,Nat.pow_two]; ac_rfl
    _ ≤ g*q*n*(q*n) := Nat.mul_le_mul_left _ (product_lower hq hn)
    _ = _ := by rw [Nat.pow_two]; ac_rfl

end Ternary.LantanaBalance
