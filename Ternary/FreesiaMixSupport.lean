import Ternary.FreesiaTailApply

/-! The moment lift needs the pointwise bound only on its sampling list. -/
namespace Ternary.FreesiaMix
open Cycle Lift
set_option maxHeartbeats 17290000
set_option maxRecDepth 17296

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
theorem moment_on (X : List α) (f g : α → Nat) (D B : Nat)
    (hk : 0<k) (h : ∀ i ∈ X, D*(f i)^k ≤ B^k*g i) :
    X.length*D*(total X f)^k ≤ (X.length*B)^k * total X g := by
  have a := Nat.mul_le_mul_left D (pool_moment X f hk)
  have b := total_le X _ _ h
  rw [total_scale,total_scale] at b
  rw [Nat.mul_pow,Nat.mul_comm X.length D,Nat.mul_assoc D X.length]
  apply Nat.le_trans a
  rw [←Nat.mul_assoc,Nat.mul_comm D,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b

end Ternary.FreesiaMix
