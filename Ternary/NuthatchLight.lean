import Ternary.NuthatchHeavy

/-! The only exception among light edges is controlled by central degree one. -/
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

def mark (L : List (Box d)) (s : Fin d) (m : Nat) (k : Fin d) :=
  if Xij L s k=m then 1 else 0

def degree (L : List (Box d)) (s : Fin d) (m : Nat) := sumI (mark L s m)

theorem unit_centre (H : Hub L s o) (t : Xij L i j = 1) : i=s ∨ j=s := by
  by_cases e : i=j
  · subst j; simp [Xij] at t
  by_cases a : i=s
  · exact .inl a
  by_cases b : j=s
  · exact .inr b
  exact (no_unit H e a b t).elim

theorem two_ends (F : Routing L s f) (p : Xij L i j=2) :
    fee L s f i j i ≤ 1 ∧ fee L s f i j j ≤ 1 ∧ (j=s → fee L s f i j j=0) := by
  have t := pick_off F (i:=i) (k:=j) (by omega)
  have r := pick_off F (i:=j) (k:=i) (by rw [Xij_symm]; omega)
  simp only [fee,toll,t,r,F.diag,p,ite_true,Nat.add_zero]
  refine ⟨hint_bit ..,hint_bit ..,?_⟩
  intro e; simp [hint,e]

theorem two_blank (H : Hub L s o) (F : Routing L s f) (ij : i ≠ j)
    (p : Xij L i j=2) (a : i ≠ s) (b : j ≠ s) :
    spend L s f i j ≤ d + 6 := by
  have u (k : Fin d) : 1 + pick s f i k ≤ fee L s f i j k + base s k := by
    have z := pick_one s f i k
    have r : Xij L i k=1 → k=s := fun t => (unit_centre H t).resolve_left a
    have t : Xij L j k=1 → k=s := fun q => (unit_centre H q).resolve_left b
    unfold fee toll hint base; rw [p]; grind
  have y := sumI_mono u
  rw [sumI_add,sumI_add,one_count,base_sum] at y
  have z := pick_axis s f i
  rw [base,ite_eq_right a] at z
  have e := budget_total L s f ij
  rw [p,show rate 2=2 by decide] at e
  have := two_ends F p
  rw [spend,seen,p,ite_eq_right (by decide),want,ite_eq_right ij,
    ite_eq_right (show ¬(i=s ∨ j=s) from fun t => t.elim a b)]
  omega

theorem two_centre (H : Hub L s o) (F : Routing L s f) (a : i ≠ s) (p : Xij L i s=2) :
    spend L s f i s ≤ d+3+degree L s 1 ∧ spend L s f i s ≤ 2*d := by
  have u (k : Fin d) : 1 + pick s f i k ≤
      fee L s f i s k + base s k + mark L s 1 k := by
    have z := pick_one s f i k
    have r : Xij L i k=1 → k=s := fun t => (unit_centre H t).resolve_left a
    unfold fee toll hint base mark; rw [p]; grind
  have y := sumI_mono u
  rw [sumI_add,sumI_add,sumI_add,one_count,base_sum] at y
  have z := pick_axis s f i
  rw [base,ite_eq_right a] at z
  have e := budget_total L s f a
  rw [p,show rate 2=2 by decide] at e
  have := two_ends F p
  have ik := (F i a).ne
  have sk : s ≠ f i := by
    intro t
    have h := (F i a).heavy
    rw [← t,p] at h; omega
  have g := sum_three_le (fee L s f i s) a ik sk
  have x : fee L s f i s (f i) = 2 := by simp [fee,toll,p,pick,a]
  rw [spend,seen,p,ite_eq_right (by decide),want,ite_eq_right a,ite_eq_left (.inr rfl)]
  unfold degree; omega

end Ternary.Nuthatch
