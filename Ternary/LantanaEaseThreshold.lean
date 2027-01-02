import Ternary.LantanaCouponAdmit

/-! An initial zero allowance needs only one unit of surplus. -/
namespace Ternary.LantanaEase
open Cycle Lift
set_option maxHeartbeats 19910000
set_option maxRecDepth 19916

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon

theorem threshold {D : Nat} {u : List Nat}
    (h : Gate c u D) (hq : 2≤q) (e : D*c^(2*(u.length+1))<q) :
    enough c (q::u) 1 0 := by
  rw [enough]
  refine ⟨hq,h _ _ ?_⟩
  rw [spend,Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.one_mul]
  exact e

end Ternary.LantanaEase
