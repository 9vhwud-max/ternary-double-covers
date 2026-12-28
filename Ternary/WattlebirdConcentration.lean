import Ternary.WattlebirdGeneral

/-! A single unordered support contributes through all six orders. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem six_below (D : Distinct i j k) (F : Fin d → Fin d → Fin d → Nat) :
    Six F i j k ≤ sumT F := by
  obtain ⟨ij,ik,jk⟩ := D
  let w (i : Fin d) := sumI (fun j => sumI (F i j))
  have t (x y z : Fin d) (e : y≠z) : F x y z+F x z y≤w x := by
    have := sumI_ge (F x y) z
    have := sumI_ge (F x z) y
    have q : sumI (F x y)+sumI (F x z)≤w x := sum_two_le (fun p => sumI (F x p)) e
    omega
  have q : w i+w j+w k≤sumT F := sum_three_le w ij ik jk
  have := t i j k jk; have := t j i k ik; have := t k i j ij
  unfold Six; omega

theorem over12 (L : List (Box d)) (i j k : Fin d) : over L i j k=over L j i k := by
  rw [over,over,size12 L i j,six12 _ i j]

theorem over23 (L : List (Box d)) (i j k : Fin d) : over L i j k=over L i k j := by
  rw [over,over,size23 L i j,six23 _ i j]

theorem concentrate (L : List (Box d)) (D : Distinct i j k) :
    6*over L i j k ≤ sumT (refund L) := by
  have t : sumT (over L)≤sumT (refund L) := by
    apply monoT
    intro p q r
    exact Nat.le_max_left _ _
  have h := six_below D (over L)
  have u : over L j i k=over L i j k := over12 L j i k
  have v : over L i k j=over L i j k := over23 L i k j
  have w : over L k i j=over L i k j := over12 L k i j
  have x : over L j k i=over L j i k := over23 L j k i
  have y : over L k j i=over L k i j := over23 L k j i
  unfold Six at h
  omega

end Ternary.Wattlebird
