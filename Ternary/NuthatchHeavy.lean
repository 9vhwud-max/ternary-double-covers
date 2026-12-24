import Ternary.NuthatchCap

/-! Full debit for an edge of multiplicity at least four, including repeated choices. -/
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

def spend (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  seen L s i j + sumI (budget L s f i j)

theorem spend_rev (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    spend L s f i j = spend L s f j i := by
  rw [spend,spend,seen_rev L s i,show budget L s f i j = budget L s f j i from
    funext (budget_rev L s f i j)]

theorem budget_total (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (ij : i ≠ j) :
    sumI (budget L s f i j) + sumI (fee L s f i j) + 2*rate (Xij L i j) =
    d*rate (Xij L i j) + fee L s f i j i + fee L s f i j j := by
  have t (k : Fin d) :
      budget L s f i j k + fee L s f i j k + rate (Xij L i j)*(base i k + base j k) =
      rate (Xij L i j) + fee L s f i j i * base i k + fee L s f i j j * base j k := by
    by_cases a : i=k
    · subst k; simp [budget,base,ij]; omega
    by_cases b : j=k
    · subst k; simp [budget,base,ij.symm]; omega
    simp [base,Ne.symm a,Ne.symm b,balance L s f ⟨ij,a,b⟩]
  have g := congrArg sumI (funext t)
  simp only [sumI_add,sumI_mul,base_sum,p_one,Nat.mul_one] at g
  rw [Nat.mul_comm d,Nat.mul_comm 2]
  exact g

theorem budget_limit (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :
    sumI (budget L s f i j) + 2*rate (Xij L i j) ≤ d*rate (Xij L i j) := by
  by_cases t : i=j
  · subst j
    have e : budget L s f i i = fun _ => 0 := by funext k; simp [budget,Xij,rate]
    rw [e,sumI_zero]; simp [Xij,rate]
  have := budget_total L s f t
  have := sum_two_le (fee L s f i j) t; omega

theorem pick_axis (s : Fin d) (f : Fin d → Fin d) (i : Fin d) :
    sumI (pick s f i) + base s i = 1 := by
  by_cases t : i=s
  · unfold pick; simp [t,base,sumI_zero]
  unfold pick; simp [t,base,sumI_delta]

theorem heavy_total (F : Routing L s f) (ij : i ≠ j) (p : 4 ≤ Xij L i j) :
    sumI (budget L s f i j) + 4 + 2*rate (Xij L i j) =
      d*rate (Xij L i j) + 2*votes s f i j + 2*(base s i + base s j) := by
  have u : fee L s f i j = fun k => 2*(pick s f i k + pick s f j k) := by
    funext k; rw [fee,toll,ite_eq_right (by omega),ite_eq_left p]
  have t := budget_total L s f ij
  simp only [u,sumI_mul,sumI_add,F.diag] at t
  have := pick_axis s f i
  have := pick_axis s f j
  unfold votes; omega

end Ternary.Nuthatch
