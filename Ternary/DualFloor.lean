import Ternary.DualBalance
import Ternary.Verified

/-! Use all 3d sections, not just the all-star test on the original.
The fee applies even to a box with many pair sides if simultaneous
physical completions never reach three directions. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}


def low (k : Nat) := if k = 0 then 4 else if k = 1 then 3 else 0

private theorem cost (n k : Nat) (nd : 9 ≤ n) :
    11 * ((n-k) * low k + 2*k*low (k-1)) ≤
      4*n * (if k ≤ 1 then 11 else if k = 2 then 4 else 0) := by
  by_cases e : k ≤ 2
  · rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [low] <;> omega
  simp [low,show k ≠ 0 by omega,show k ≠ 1 by omega,show k-1 ≠ 0 by omega,show k-1 ≠ 1 by omega]

theorem section_floor (cov : Double L) (nd : 9 ≤ d) : 66 ≤ total L (feeBox L) := by
  cases d with
  | zero => contradiction
  | succ d =>
    have a := lift_cost low 8 (fun _ h => fee_min h) L cov
    have b := Nat.mul_le_mul_left 11 a
    rw [←total_scale] at b
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(d+1) by omega)
    rw [←total_scale]
    refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) b) ?_
    · omega
    apply total_le; intro x _
    apply Nat.le_trans (cost _ _ nd)
    apply Nat.mul_le_mul_left
    by_cases r : Rich L x 3
    · have u := sparse_support r
      simp [feeBox,r,show ¬pairs x ≤ 1 by omega,show pairs x ≠ 2 by omega]
    by_cases s : Rich L x 2
    · have u := sparse_support s
      simp [feeBox,r,s,show ¬pairs x ≤ 1 by omega]; split <;> omega
    simp [feeBox,r,s]; repeat' first | omega | split

theorem dimension (cov : Double L) (bad : L.length < 2^d) : 9 ≤ d := by
  by_cases z : d = 0
  · subst d
    have e : L = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at bad; omega)
    subst L; have := cov (); contradiction
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt (through_eight_verified (by omega) (by omega) cov) (Nat.le_of_lt bad))

end Ternary.Active.Refine.Foot.Offset.Dual
