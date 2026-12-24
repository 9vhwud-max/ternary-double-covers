import Ternary.SkylarkPerimeter

/-! Two rates for internal edges with an isolated centre. -/
namespace Ternary.Skylark
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}
open Wagtail Nuthatch

variable {A B : Fin d → Fin d → Fin d → Nat}

def inside (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  seen L s i j + sumI (trim L s (budget L s f) i j)

theorem reduced (F : Routing L s f) (g : ∀ i, Xij L s i=0) (i j : Fin d) :
    inside L s f i j + rate (Xij L i j) ≤ spend L s f i j := by
  have y : Xij L i j = 0 → budget L s f i j s = 0 := by
    intro p; simp [budget,p,rate]
  have t := remove_pivot y
  unfold inside spend
  by_cases a : s=i
  · subst i; rw [g,show rate 0=0 by decide]; omega
  by_cases b : s=j
  · subst j; rw [Xij_symm L i s,g,show rate 0=0 by decide]; omega
  have p := pick_off F (i:=i) (k:=s) (by rw [Xij_symm,g]; decide)
  have q := pick_off F (i:=j) (k:=s) (by rw [Xij_symm,g]; decide)
  have x : budget L s f i j s = rate (Xij L i j) := by
    simp [budget,Nuthatch.fee,Nuthatch.toll,hint,a,b,p,q]
  omega

theorem large (hd : 6 ≤ d) (F : Routing L s f) (g : ∀ i, Xij L s i=0)
    (ij : i ≠ j) (p : 4 ≤ Xij L i j) :
    inside L s f i j + Xij L i j ≤ (d-1)*Xij L i j + 2*votes s f i j := by
  have t : seen L s i j + 2*(base s i + base s j) = 8 := by
    unfold seen want base; grind
  have e := heavy_total F ij p
  have a := rate_compare (d:=d-1) p (by omega)
  have b := reduced F g i j
  have c : (d-1)*rate (Xij L i j)+rate (Xij L i j) = d*rate (Xij L i j) := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  unfold spend at b
  omega

theorem dual (hd : 6 ≤ d) (H : Hub L s o) (F : Routing L s f)
    (g : ∀ i, Xij L s i=0) (i j : Fin d) :
    inside L s f i j ≤ (d-1)*Xij L i j ∧
    (8 ≤ d → inside L s f i j + Xij L i j ≤ (d-1)*Xij L i j + 2*votes s f i j) := by
  have b := reduced F g i j
  have t := normal_price hd H F i j
  by_cases z : Xij L i j=0
  · rw [z,Nat.mul_zero] at t ⊢; omega
  have ij : i ≠ j := by intro e; subst j; simp [Xij] at z
  have a : i ≠ s := by intro e; subst i; exact z (g j)
  have l : j ≠ s := by intro e; subst j; exact z ((Xij_symm L i s).trans (g i))
  by_cases p : 4 ≤ Xij L i j
  · have := large hd F g ij p
    have := (vote_price H F i j).1
    omega
  by_cases u : Xij L i j=2
  · have := two_blank H F ij u a l
    rw [u,show rate 2=2 by decide] at b
    rw [u]; omega
  have w := no_unit H ij a l
  have h : Xij L i j=3 := by omega
  have m := budget_limit L s f i j
  have r : seen L s i j ≤ 8 := by unfold seen want; grind
  unfold spend at b
  rw [h,show rate 3=2 by decide] at b m
  rw [h]; omega

end Ternary.Skylark
