import Ternary.NuthatchLight

/-! Pool the possible central double-edge shortfall against unused central unit-edge capacity. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def stake (L : List (Box d)) (s : Fin d) (m : Nat) (i j : Fin d) :=
  base s i * mark L s m j + base s j * mark L s m i

def excess (L : List (Box d)) (s : Fin d) := degree L s 1 + 5 - d

theorem stake_rev (L : List (Box d)) (s : Fin d) (m : Nat) (i j : Fin d) :
    stake L s m i j = stake L s m j i := Nat.add_comm _ _

theorem stake_centre (i0 : i ≠ s) (L : List (Box d)) (m : Nat) :
    stake L s m i s = if Xij L i s = m then 1 else 0 := by
  simp [stake,base,mark,i0,Xij_symm L s i]

theorem stake_blank (a : i ≠ s) (b : j ≠ s) (L : List (Box d)) (m : Nat) :
    stake L s m i j = 0 := by simp [stake,base,a,b]

theorem stake_total (L : List (Box d)) (s : Fin d) (m : Nat) :
    plane (stake L s m) = 2*degree L s m := by
  let F := fun i j => mark L s m i * base s j
  have x : stake L s m = fun i j => F i j + F j i := by
    funext i j; simp [stake,F,Nat.mul_comm,Nat.add_comm]
  have e : plane (fun i j => F j i) = plane F := (Sora.transpose F).symm
  have g : plane F = degree L s m := by
    simp only [F,plane,sumI_mul,base_sum,Nat.mul_one,degree]
  rw [x,plane_sum,e,g]; omega

theorem degree_sum (L : List (Box d)) (s : Fin d) :
    degree L s 1 + degree L s 2 + 1 ≤ d := by
  have t (i) : mark L s 1 i + mark L s 2 i + base s i ≤ 1 := by
    by_cases a : i=s
    · subst i; simp [mark,base,Xij]
    unfold mark base; grind
  have z := sumI_mono t
  rw [sumI_add,sumI_add,base_sum,one_count] at z
  exact z

theorem pair_rebate {A B : Nat} (hd : 8 ≤ d) (t : A+B+1 ≤ d) :
    (A+5-d)*B ≤ A := by
  by_cases e : A+5 ≤ d
  · rw [Nat.sub_eq_zero_of_le e,Nat.zero_mul]; omega
  have h : B ≤ 3 := by omega
  rcases (show B=0 ∨ B=1 ∨ B=2 ∨ B=3 by omega) with h|h|h|h <;> rw [h] <;> omega

theorem fund (hd : 8 ≤ d) (L : List (Box d)) (s : Fin d) :
    excess L s * plane (stake L s 2) ≤ plane (stake L s 1) := by
  rw [stake_total,stake_total,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 (pair_rebate hd (degree_sum L s))

end Ternary.Nuthatch
