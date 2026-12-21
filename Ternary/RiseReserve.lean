import Ternary.RiseCompare

/-! Quadratic surplus on the first three layers, and a congruence refinement in dimension nine. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}


private theorem monotone {n m : Nat} (h : n ≤ m) : tri n ≤ tri m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tri]; omega

private theorem small (n : Nat) : tri n ≤ 2^n ∧ n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [tri,Nat.pow_succ]; have := Nat.two_pow_pos n; omega

def addOn (d : Nat) := 12*tri (d-1)+48

theorem saved (cov : Double L) (hd : 9 ≤ d) :
    18*2^d + addOn d + 10*C L 0 ≤ 2^d * total L rate + Boost.gain L := by
  have h := boost cov hd
  have m := minimum cov hd
  have b : 28 ≤ tri (d-1) := monotone (show 8 ≤ d-1 by omega)
  have t : tri d = tri (d-1)+(d-1) := by cases d with
    | zero => contradiction
    | succ d => rfl
  have u : beta d ≤ 6*2^d := by unfold beta; have := small d; omega
  have y := Nat.mul_le_mul_right (total L rate - 18) u
  have w (r : Nat) : r*(total L rate - 18)+r*18 = r*total L rate := by
    rw [←Nat.mul_add,Nat.sub_add_cancel m]
  have q := w (beta d); have j := w (6*2^d)
  rw [Nat.mul_assoc] at y
  rw [Nat.mul_assoc,Nat.mul_assoc 6 _ 18,Nat.mul_assoc 6 _ (total L rate)] at j
  unfold addOn
  have f : beta d+24=2*tri (d-1) := by unfold beta; omega
  omega

theorem reserve (cov : Double L) (hd : 9 ≤ d) (idx : Index L D) :
    18*2^d + addOn d + 10*C L 0 ≤ credit L D :=
  Nat.le_trans (saved cov hd) (stronger cov idx)


theorem nine {L : List (Box 9)} (cov : Double L) :
    18 * 512 + 404 ≤ 512 * total L rate + Boost.gain L := by
  have m := minimum cov (by decide)
  have eq : total L rate = 3*C L 0 + 2*C L 1 + C L 2 := by
    unfold C rate
    rw [←total_scale,←total_scale,←total_plus,←total_plus]
    apply congrArg (total L)
    funext x; split <;> split <;> split <;> omega
  by_cases a : 19 ≤ total L rate
  · omega
  have bo := saved cov (by decide)
  rw [show addOn 9 = 384 by rfl] at bo
  obtain ⟨k,h⟩ := volume_low cov
  by_cases p : C L 0 = 0
  · obtain ⟨_,r⟩ := sparse_axes cov p
    have j : C L 1 = 3 ∨ C L 1 = 7 := by omega
    rcases j with u|u
    · obtain ⟨s,t,w⟩ := Joint.star cov p u
      have := (matching_bound cov p t w).1; omega
    have := r u; omega
  omega

end Ternary.Active.Refine.Foot.Offset.Free.Rise
