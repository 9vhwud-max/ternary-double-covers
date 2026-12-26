import Ternary.LapwingCharge

/-! Multiplicative count of successful tables and a truncated product estimate. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

/-- Unnormalised product count for full rank after d columns. -/
def quota (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => ((N n - 2^d) * N n) * quota n d

abbrev population (n d : Nat) := (N n * N n)^d

theorem winning (n : Nat) (x : Point d) :
    quota n d ≤ total (tables n d) (fun T => test T x) := by
  induction d with
  | zero =>
    have a : Thin (n := n) atom := by
      intro b
      rw [atom_eq]
      split <;> omega
    simp [tables,words,test,empty_count,ok,a,quota]; exact Nat.le_refl _
  | succ d ih =>
    rw [tables,words_step,flip_sum,quota]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ih x.2)) ?_
    rw [← total_scale]
    apply total_le
    exact fun T _ => survive T x.2 x.1

theorem population_step (n d : Nat) :
    population n (d+1) = (N n * N n) * population n d := by
  rw [population,Nat.pow_succ,Nat.mul_comm]

theorem ratio_step {a b c e : Nat} (p : a * population n d ≤ b * quota n d)
    (r : c * N n ≤ e * (N n - 2^d)) :
    a*c*population n (d+1) ≤ b*e*quota n (d+1) := by
  rw [population_step,quota]
  calc
    _ = a*population n d * (c*N n) * N n := by ac_rfl
    _ ≤ b*quota n d * (e*(N n - 2^d)) * N n := Nat.mul_le_mul_right _ (Nat.mul_le_mul p r)
    _ = _ := by ac_rfl

theorem crude (n d : Nat) :
    (N n - 2^d) * population n d ≤ N n * quota n d := by
  induction d with
  | zero =>
    simp [population,quota]
  | succ d ih =>
    have r := ratio_step (c := N n - 2^d) (e := N n) ih
      (Nat.le_of_eq (Nat.mul_comm _ _))
    have k : (N n - 2^(d+1))*N n ≤ (N n - 2^d)*(N n - 2^d) := by
      by_cases h : 2^d ≤ N n
      · have e := Nat.mul_le_mul_right (2^d) (Nat.sub_le (N n) (2^d))
        rw [Nat.mul_comm (N n) (2^d)] at e
        rw [Nat.pow_succ,Nat.sub_mul,Nat.mul_assoc,Nat.mul_comm 2 (N n),
          ← Nat.mul_assoc,Nat.mul_sub,Nat.sub_mul]
        rw [Nat.sub_sub]
        apply Nat.sub_le_sub_left
        omega
      · rw [show N n - 2^(d+1) = 0 by rw [Nat.pow_succ];omega]
        simp
    have z := Nat.le_trans (Nat.mul_le_mul_right (population n (d+1)) k) r
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N n by exact Nat.pow_pos (by omega))
    rw [← Nat.mul_assoc,Nat.mul_comm (N n) (N n - 2^(d+1)),← Nat.mul_assoc]
    exact z

end Ternary.Lapwing
