import Ternary.HyacinthAveragePrice

/-! No improvement from the cutoff data alone. -/
namespace Ternary.HyacinthAverage
open Cycle Lift
set_option maxHeartbeats 18330000
set_option maxRecDepth 18336

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
open HyacinthProfile
open HyacinthIntegral
theorem sharp (p : Scale q m) (h : H≤m) : stack q m (debit H)=H*q := by
  induction m generalizing H with
  | zero =>
    simp [stack,show H=0 by omega]
  | succ m ih =>
    have z : Scale q m := ⟨p.1,fun i l => p.2 i (by omega)⟩
    rw [stack,rising,ite_eq_right (by omega)]
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst H
      have w : stack q m (debit (m+1))=stack q m (debit m) := by
        have aux : ∀ k, k≤m → stack q k (debit (m+1))=stack q k (debit m) := by
          intro k l
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [stack,stack,ihk (by omega),rising,rising,(stationary q (d:=k+1)
              (H:=m) (by omega)).1]
        exact aux _ (Nat.le_refl _)
      rw [w,ih z (Nat.le_refl m),(jump q m).1,Nat.mul_comm (q/(m+1)),Nat.mul_div_cancel' (z.2 m (Nat.le_refl m)),
        Nat.succ_mul]
    · rw [ih z (by omega),show debit H (m+1)=0 by simp [debit,show ¬m+1≤H by omega],
        Nat.mul_zero,Nat.add_zero]

end Ternary.HyacinthAverage
