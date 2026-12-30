import Ternary.JackbirdUpper
import Ternary.CometBuild

/-! When the root estimate beats the logarithmic barrier. -/
namespace Ternary.Longtailed
open Cycle Lift
set_option maxHeartbeats 6530000
set_option maxRecDepth 6536

open Jackbird CometBuild

theorem tail (k : Nat) :
    (2*(k+26)+3)^2 * 125^2 ≤ 2^(k+26) := by
  induction k with
  | zero => exact of_decide_eq_true rfl
  | succ k ih =>
    have a : (2*(k+1+26)+3)^2 ≤ (2*(k+26)+3)^2 * 2 := by
      have b : (2*(k+1+26)+3)^2 + (4*k^2+212*k+2801) =
          (2*(k+26)+3)^2 * 2 := by grind
      omega
    calc
      _ ≤ (2*(k+26)+3)^2 * 2 * 125^2 := Nat.mul_le_mul_right _ a
      _ = (2*(k+26)+3)^2 * 125^2 * 2 := by grind
      _ ≤ 2^(k+26) * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [←Nat.pow_succ]

theorem scales {n : Nat} (a : 2^26 ≤ n) :
    ∃ k, 26 ≤ k ∧ 2^k ≤ n ∧ n ≤ 2^(k+1) := by
  induction n with
  | zero => exact False.elim ((by decide : ¬ 2^26 ≤ (0:Nat)) a)
  | succ n ih =>
    by_cases e : n < 2^26
    · exact ⟨26,Nat.le_refl _,a,by omega⟩
    obtain ⟨k,b,c,d⟩ := ih (by omega)
    by_cases m : n+1 ≤ 2^(k+1)
    · exact ⟨k,b,by omega,m⟩
    refine ⟨k+1,by omega,by omega,?_⟩
    rw [Nat.pow_succ 2 (k+1)]
    omega

end Ternary.Longtailed
