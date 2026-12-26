import Ternary.LapwingProduct

/-! Uniform 4725/16384 by leaving the last four fresh columns unrounded. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

theorem crude_ratio {a b : Nat} (e : a*N n ≤ b*(N n - 2^d)) :
    a * population n d ≤ b * quota n d := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N n by exact Nat.pow_pos (by omega))
  calc
    _ = (a*N n)*population n d := by ac_rfl
    _ ≤ (b*(N n - 2^d))*population n d := Nat.mul_le_mul_right _ e
    _ = b*((N n - 2^d)*population n d) := Nat.mul_assoc _ _ _
    _ ≤ b*(N n*quota n d) := Nat.mul_le_mul_left _ (crude n d)
    _ = _ := by ac_rfl

theorem uniform (n : Nat) : 4725 * population n n ≤ 16384 * quota n n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | d+4 =>
    have e : N (d+4) = 16 * 2^d := by
      unfold N
      rw [Nat.pow_add,Nat.mul_comm]
    have a : 15 * population (d+4) d ≤ 16 * quota (d+4) d :=
      crude_ratio (by rw [e];omega)
    have b := ratio_step (c := 15) (e := 16) a (by rw [e];omega)
    have c := ratio_step (c := 7) (e := 8) b (by rw [e,Nat.pow_succ];omega)
    have f := ratio_step (c := 3) (e := 4) c (by rw [e,Nat.pow_add];omega)
    exact ratio_step (c := 1) (e := 2) f (by rw [e,Nat.pow_add];omega)

theorem pop_pos (n d : Nat) : 0 < population n d := by
  have e : 0 < N n := Nat.pow_pos (by omega)
  exact Nat.pow_pos (Nat.mul_pos e e)

theorem quota_pos (n : Nat) : 0 < quota n n := by
  have := uniform n
  have := pop_pos n n
  omega

end Ternary.Lapwing
