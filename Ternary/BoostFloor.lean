import Ternary.BoostEdge

/-! Rounding the gain against the simultaneous completion capacity. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Boost
open Dual Lower Chart SupportCode Joint
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Pair d)} {x : Window d}

private theorem parity (n : Nat) : 3^n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem six (h : Double L) : 6 ≤ 3*C L 0 + 2*C L 1 := by
  obtain ⟨m,hm⟩ := volume_low h
  have := parity d
  by_cases a : C L 0=0
  · have b : C L 1 % 2 = 1 := by omega
    rw [←sum_Xi] at b
    obtain ⟨i,t⟩ := find_odd _ b
    have := Xi_no_one h a i
    have q := sumI_ge (Xi L) i
    rw [sum_Xi] at q
    omega
  omega

private theorem many_twos {L : List (Box (d+1))} (h : Double L)
    (a : C L 0 = 2) (b : C L 1 = 0) : 3*(d+1) ≤ 2*C L 2 := by
  have rows (i : Fin (d+1)) :
      18 ≤ 3*sum3 (fun v => C (restrictList L i v) 0) +
         2*sum3 (fun v => C (restrictList L i v) 1) := by
    have := six (restrict_double h i 0)
    have := six (restrict_double h i 1)
    have := six (restrict_double h i 2)
    simp only [sum3]; omega
  have e (n : Nat) : sumI (fun _ : Fin n => 18) = 18*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih]; omega
  have u := sumI_mono rows
  rw [e,sumI_add,sumI_mul,sumI_mul,all_axes,all_axes,a,b,Nat.mul_zero,show 1+1=2 by rfl] at u; omega

theorem strict_gain (cov : Double L) (nd : 9 ≤ d) (tight : total L rate ≤ 18) :
    4 ≤ gain L := by
  have eq : total L rate = 3*C L 0 + 2*C L 1 + C L 2 := by
    unfold C rate
    rw [←total_scale,←total_scale,←total_plus,←total_plus]
    apply congrArg (total L)
    funext x; split <;> split <;> split <;> omega
  have g := price_first L
  have m := six cov
  obtain ⟨k,h⟩ := volume_low cov
  have t := parity d
  by_cases v : 10 ≤ 3*C L 0 + 2*C L 1
  · omega
  have cases : C L 0 = 0 ∧ C L 1 = 3 ∨ C L 0 = 2 ∧ C L 1 = 0 := by omega
  rcases cases with y|y
  · obtain ⟨s,u,z⟩ := Joint.star cov y.1 y.2
    have := (matching_bound cov y.1 u z).1
    omega
  · cases d with
    | zero => contradiction
    | succ d => have := many_twos cov y.1 y.2; omega

theorem credit_floor (cov : Double L) (idx : Index L D) (nd : 9 ≤ d) :
    18 * 2^d + 4 ≤ credit L D := by
  have e := stronger cov idx
  have h := minimum cov nd
  rw [Nat.mul_comm 18]
  by_cases t : total L rate ≤ 18
  · have := strict_gain cov nd t
    have := Nat.mul_le_mul_left (2^d) h
    omega
  have k := Nat.mul_le_mul_left (2^d) (show 19 ≤ total L rate by omega)
  have q : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d by omega)
  omega

theorem necessary (cov : Double L) (idx : Index L D) (bad : L.length < 2^d) :
    96 * (2^d - L.length) + 289 ≤ D.length + total D (slot L) ∧
    48 * (2^d - L.length) + 145 ≤ D.length ∧
    (total D (slot L) = 0 → 385 ≤ D.length) := by
  have a := paired cov idx
  have nd := dimension cov bad
  have m := minimum cov nd
  have s : 2^d * (96 * 2^d + 288) <
      2^d * (96 * L.length + D.length + total D (slot L)) := by
    by_cases t : total L rate ≤ 18
    · have g := strict_gain cov nd t
      have z := Nat.mul_le_mul_left (2^d) (show 96 * 2^d + 288 ≤ 96 * 2^d + 16 * total L rate by omega)
      omega
    have := Nat.mul_lt_mul_of_pos_left
      (show 96 * 2^d + 288 < 96 * 2^d + 16 * total L rate by omega) (Nat.two_pow_pos d)
    omega
  have := Nat.lt_of_mul_lt_mul_left s
  have t : total D (slot L) ≤ total D (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at t
  omega

theorem required (cov : Double L) (bad : L.length < 2^d) :
    ∃ D, Catalogue L D ∧ 193 ≤ D.length ∧
      (total D (slot L) = 0 → 385 ≤ D.length) := by
  obtain ⟨D,h⟩ := list_exists L
  have r := necessary cov (listed h) bad
  exact ⟨D,h,by omega,r.2.2⟩

theorem sparse (cov : Double L) (idx : Index L D) (size : D.length ≤ 192) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt; intro bad
  have := necessary cov idx bad; omega

end Ternary.Active.Refine.Foot.Offset.Free.Boost
