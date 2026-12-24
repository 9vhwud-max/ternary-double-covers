import Ternary.NuthatchDemand

/-! An isolated pair of multiplicity two needs at most one unit after the rank-three allowance. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding loadAt
variable {f : Fin d → Fin d}

open Wagtail

theorem load_le (L : List (Box d)) (D : Distinct i j k) (w : Z) :
    loadAt L i j k w ≤ Xij L i j + count L i j k := by
  rw [← Sora.pair_total L D.1,count,← total_plus]
  unfold loadAt freqAt packet
  apply total_le; intro x _
  rcases hit_bit x k w with t|t <;> simp [t]

theorem small_col (H : Hub L s o) (P : Strip L i j k) (w : Z) :
    col L s o i j k w + col L s o j i k w ≤
      2*(loadAt L i j k w-2) + 2*bonus s o j k w + 2*bonus s o i k w := by
  by_cases t : j=s ∧ w=o k
  · obtain ⟨e,r⟩ := t; subst s; subst w
    have z : bonus j o j k (o k) = 1 := by simp [bonus]
    rw [col_blocked,z]
    have := P.col_limit H (o k); omega
  by_cases u : i=s ∧ w=o k
  · obtain ⟨e,r⟩ := u; subst s; subst w
    have z : bonus i o i k (o k) = 1 := by simp [bonus]
    rw [col_blocked,z]
    have h := P.rev.col_limit H (o k); rw [load_rev L j i] at h; omega
  have r : j=s → w ≠ o k := fun e f => t ⟨e,f⟩
  have e : i=s → w ≠ o k := fun x y => u ⟨x,y⟩
  have p := P.ordinary H r e
  have a := P.active H r
  have b := P.rev.active H e
  rw [load_rev L j i] at b
  unfold rate at p
  by_cases z : loadAt L i j k w < 3
  · by_cases ha : 0 < col L s o i j k w
    · have := a ha; omega
    by_cases hb : 0 < col L s o j i k w
    · have := b hb; omega
    omega
  omega

theorem tiny (H : Hub L s o) (P : Strip L i j k) (a : Xij L i j=2)
    (c : count L i j k ≤ 2) :
    cells L s o i j k + cells L s o j i k ≤
      2*count L i j k + 2*base s j + 2*base s i := by
  have z : sum3 (fun w => loadAt L i j k w-2) ≤ count L i j k := by
    have t := load_sum L P.dist
    have := load_le L P.dist 0; have := load_le L P.dist 1; have := load_le L P.dist 2
    simp only [sum3] at t ⊢; omega
  have u := small_col H P 0
  have v := small_col H P 1
  have w := small_col H P 2
  have e := bonus_sum s o j k; have g := bonus_sum s o i k
  simp only [cells,sum3] at z e g ⊢; omega

theorem two_strip (H : Hub L s o) (P : Strip L i j k) (a : Xij L i j=2) :
    5*(net L s o i j k + net L s o j i k) ≤ 5 + 12*count L i j k := by
  have p := base_cells H P.dist
  have r := base_cells H P.rev.dist
  rw [net_strip P,net_strip P.rev,strip_offer P (by omega),
    strip_offer P.rev (by rw [Xij_symm L j]; omega)]
  by_cases c : count L i j k ≤ 2
  · have t := tiny H P a c
    have e : base s j + base s i ≤ 1 := by
      have := P.dist.1; unfold base; grind
    omega
  have g := P.joint H
  rw [a,show rate 2=2 by decide] at g; omega

end Ternary.Nuthatch
