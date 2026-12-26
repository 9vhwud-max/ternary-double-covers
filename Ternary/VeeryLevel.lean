import Ternary.VeerySpread

/-! Necessary concentration at every integer threshold. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem high_fee {H : Nat → Nat} (h : Covers L r b H) (n : Nat) :
    (List.filter (fun i => decide (H i ≤ n)) (axes r b)).length * 2^d ≤
    n * market L r b := by
  have g (A : List Nat) (u : ∀ i ∈ A, H i ≤ n) :
      A.length * 2^d ≤ n * total A (quote L r b) := by
    have e := total_le A (fun _ => 2^d) (fun i => n * quote L r b i)
      (fun i hi => Nat.le_trans (reciprocal h i) (Nat.mul_le_mul_right _ (u i hi)))
    rw [Nat.mul_comm A.length]
    simpa only [total_const,total_scale] using e
  let A := axes r b
  let f := fun i => decide (H i ≤ n)
  have z : total (A.filter f) (quote L r b) ≤ total A (quote L r b) := by
    generalize A = v
    induction v with
    | nil => exact Nat.le_refl _
    | cons i v ih =>
      rw [List.filter_cons]
      split <;> simp only [total_cons] <;> omega
  exact Nat.le_trans (g (A.filter f) (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2))
    (Nat.mul_le_mul_left _ z)

theorem concentration (x : ¬ Paid L r a) {H : Nat → Nat} (h : Covers L r a.1 H)
    {n : Nat} (hn : 0 < n) :
    (List.filter (fun i => decide (H i ≤ n)) (axes r a.1)).length <
    (if units a = 1 then 4 else 1)*n := by
  have y := high_fee h n
  unfold Paid Enough at x
  have p : 0 < 2^(bridges r a.1) := Nat.pow_pos (by decide)
  generalize 2^(bridges r a.1) = m at *
  have z : market L r a.1 < (if units a = 1 then 4 else 1)*2^d := by
    apply Nat.lt_of_not_ge
    intro e
    have u := Nat.mul_le_mul_right m e
    by_cases ox : units a = 1
    · rw [ite_eq_left ox] at x u
      exact x (Nat.le_trans u (Nat.le_add_left _ _))
    · rw [ite_eq_right ox] at x u
      rw [Nat.one_mul] at u
      exact x (Nat.le_trans u (Nat.le_add_left _ _))
  have zz := Nat.mul_lt_mul_of_pos_left z hn
  rw [← Nat.mul_assoc,Nat.mul_comm n (if units a = 1 then 4 else 1)] at zz
  apply Nat.lt_of_not_ge
  intro e
  have t := Nat.mul_le_mul_right (2^d) e
  omega

end Ternary.Veery
