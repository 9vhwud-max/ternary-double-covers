import Ternary.LantanaChainBinary

/-! An auxiliary quantity that squares at every extra row. -/
namespace Ternary.LantanaWhole
open Cycle Lift
set_option maxHeartbeats 19930000
set_option maxRecDepth 19936

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d n m r q k t g s c a b : Nat}
open LantanaSplit LantanaBound LantanaLadder
open LantanaAlgebra
open LantanaDesign
open LantanaRatio
open LantanaCoupon
open LantanaEase
open LantanaChain

def potential (c n : Nat) := 2*c^(2*n+4)*ratio c n

theorem potential_step (c n : Nat) (hc : 2≤c) :
    potential c (n+1) ≤ potential c n ^ 2 := by
  have e : oddWidth (LantanaRatio.loadAt c n) ≤ 2*LantanaRatio.loadAt c n := by
    have v := load_large hc n
    unfold oddWidth
    omega
  unfold potential
  rw [ratio]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))
  unfold LantanaRatio.loadAt
  have eq : c^(2*(n+1)+4)*c^(2*(n+1))=c^(2*n+4)*c^(2*n+4) := by
    rw [←Nat.pow_add,←Nat.pow_add,show 2*(n+1)+4+2*(n+1)=2*n+4+(2*n+4) by omega]
  rw [Nat.pow_two]
  exact Nat.le_of_eq (by
    calc
      _ = (c^(2*(n+1)+4)*c^(2*(n+1)))*(2*2*ratio c n*ratio c n) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl)

end Ternary.LantanaWhole
