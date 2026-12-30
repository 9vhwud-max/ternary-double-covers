import Ternary.LongtailedRate

/-! A strict improvement over every cycle schedule. -/
namespace Ternary.Longtailed
open Cycle Lift
set_option maxHeartbeats 6530000
set_option maxRecDepth 6536

open Jackbird CometBuild

theorem cross {n k e : Nat} (a : 26 ≤ k) (b : 2^k ≤ n)
    (q : n*e^2 ≤ 125^2*4^n) : (2*(k+1)+1)*e ≤ 2^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 26 j] at b ⊢
  let W := 2*(j+26+1)+1
  have m : W^2*125^2 ≤ n := by
    have o : W = 2*(j+26)+3 := by unfold W; omega
    rw [o]
    exact Nat.le_trans (tail j) b
  have l : W*e*(W*e) ≤ 2^n*2^n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 125^2 by decide)
    calc
      _ = W^2*125^2*e^2 := by grind
      _ ≤ n*e^2 := Nat.mul_le_mul_right _ m
      _ ≤ 125^2*4^n := q
      _ = _ := by rw [show 4^n = 2^n*2^n from Nat.mul_pow 2 2 n]
  change W*e ≤ _
  apply Nat.le_of_not_gt
  intro f
  have r := Nat.mul_le_mul (Nat.succ_le_of_lt f) (Nat.succ_le_of_lt f)
  have t := Nat.le_trans r l
  rw [Nat.succ_mul,Nat.mul_succ,Nat.add_succ] at t
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) t)

theorem beats_cycles {n : Nat} (a : 2^26 ≤ n) :
    ∃ e, Realized n (2^n+e) ∧ ∀ f, CometBuild.Schedule n f → e < f := by
  obtain ⟨k,d,b,c⟩ := scales a
  obtain ⟨e,g,q⟩ := sqrt_upper n
  refine ⟨e,g,?_⟩
  intro f s
  have u := cross d b q
  have v := CometBuild.barrier (Nat.succ_pos k) c s
  exact Nat.lt_of_not_le fun m =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ m) u) v

end Ternary.Longtailed
