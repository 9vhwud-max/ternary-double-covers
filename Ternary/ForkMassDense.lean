import Ternary.ForkMassPure

/-! Quantitative alternatives for simultaneous three-way intersections. -/
namespace Ternary.Active.Refine.Cascade.ForkCount
open Lower Chart
open scoped Classical
variable {d : Nat} {L : List (Box d)}

private theorem volume (cov : Double L) :
    2 * (census 1 1 (lit L) + census 1 1 (elsewhere L)) +
      2 * census 1 1 (Outer.high L) ≤ 2^d * L.length := by
  have h := Relax.mass cov (fun _ => 1)
  simp only [subtotal,Nat.one_mul] at h
  change 2 * census 1 1 (occupied L) + 2 * census 1 1 (Outer.high L) ≤
    census 1 1 (count L) at h
  have e := congrArg (census 1 1) (funext (untouched L))
  rw [census_add] at e
  rw [census_count] at h
  omega

theorem joint_mass (cov : Double L) (five : Five L) :
    13500 * 4^d + 1750 * census 1 1 (single L) + 1620 * census 1 1 (rest L) +
      9 * census 1 1 (gap L) + 2700 * census 1 1 (Outer.high L) ≤
    14850 * (2^d * L.length) := by
  have := pure_cross cov five
  have := spill cov five
  have := volume cov
  omega

theorem dense_required (cov : Double L) (five : Five L) :
    540 * 4^d + 70 * census 1 1 (single L) + 90 * census 1 1 (Outer.high L) ≤
      585 * (2^d * L.length) + 18 * census 1 1 (dense L) := by
  have := (triple cov five).2
  have := pure_mass cov five
  have := volume cov
  omega

theorem dense_count (cov : Double L) (five : Five L) :
    54 * 4^d + 7 * census 1 1 (single L) + 6 * census 1 1 (Outer.high L) ≤
      57 * (2^d * L.length) + 9 * census 1 1 (dense L) := by
  have := (triple cov five).1
  have := pure_mass cov five
  have := volume cov
  omega

theorem low_overlap (cov : Double L) (five : Five L)
    (none : ∀ x, meet L x ≤ 2) : 18 * 2^d ≤ 19 * L.length := by
  have e (x) : dense L x = 0 := ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le (none x)))
  have h := dense_count cov five
  rw [funext e,census_const,Nat.zero_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm (2^d) 18,Nat.mul_left_comm (2^d) 19,
    ← Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem no_four (cov : Double L) (five : Five L)
    (none : ∀ x, meet L x ≤ 3) : 12 * 2^d ≤ 13 * L.length := by
  have r (x) : meet L x ≤ 3 * lit L x := by
    have := none x; unfold lit; split <;> omega
  have e := census_mono 1 1 r
  rw [census_mul,(moments cov five).1] at e
  have := pure_mass cov five
  have := volume cov
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm (2^d) 12,Nat.mul_left_comm (2^d) 13,
    ← Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Cascade.ForkCount
