import Ternary.NuthatchPool

/-! Two price scales for every edge. Unit edges supply exactly the credit required by the pool. -/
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

theorem rate_compare {p : Nat} (h : 4 ≤ p) (u : 0 < d) :
    d*rate p + 4+p ≤ d*p + 2*rate p := by
  have lo : rate p ≤ p := by unfold rate; omega
  have e : d*rate p + (p-rate p) ≤ d*p := by
    have a := Nat.mul_le_mul_left (d-1) lo
    have z (m : Nat) : (d-1)*m + m = d*m := by
      rw [← Nat.succ_mul,show (d-1).succ = d by omega]
    have := z p; have := z (rate p); omega
  unfold rate at e ⊢; omega

theorem heavy_spend (hd : 6 ≤ d) (F : Routing L s f) (ij : i ≠ j) (p : 4 ≤ Xij L i j) :
    spend L s f i j ≤ d*Xij L i j ∧
    spend L s f i j + Xij L i j ≤ d*Xij L i j + 2*votes s f i j := by
  have t : seen L s i j + 2*(base s i + base s j) = 8 := by
    unfold seen want base; grind
  have e := heavy_total F ij p
  have g := rate_compare (d:=d) p (by omega)
  have := pick_one s f i j; have := pick_one s f j i
  unfold spend; unfold votes at *; omega

theorem normal_price (hd : 6 ≤ d) (H : Hub L s o) (F : Routing L s f) (i j : Fin d) :
    spend L s f i j ≤ d*Xij L i j := by
  have g := budget_limit L s f i j
  by_cases ij : i=j
  · subst j; simp [Xij,rate] at g
    simp [spend,seen,Xij,g]
  by_cases p : 4 ≤ Xij L i j
  · exact (heavy_spend hd F ij p).1
  by_cases x : Xij L i j=2
  · by_cases a : i=s
    · subst i; rw [spend_rev,Xij_symm]
      have y : Xij L j s = 2 := (Xij_symm L _ _).trans x
      rw [y,Nat.mul_comm d]
      exact (two_centre H F (Ne.symm ij) y).2
    by_cases b : j=s
    · subst j; rw [x,Nat.mul_comm d]
      exact (two_centre H F a x).2
    have t := two_blank H F ij x a b; rw [x]; omega
  by_cases y : Xij L i j=1
  · have u := unit_centre H y
    have t : seen L s i j ≤ 6 := by unfold seen want; grind
    rw [y,show rate 1=0 by decide,Nat.mul_zero] at g
    rw [y]; unfold spend; omega
  rcases (show Xij L i j=0 ∨ Xij L i j=3 by omega) with t|t
  · rw [t,show rate 0=0 by decide,Nat.mul_zero] at g
    rw [spend,seen,t,ite_eq_left rfl]; omega
  have r : seen L s i j ≤ 8 := by unfold seen want; grind
  rw [t,show rate 3=2 by decide] at g
  rw [spend,t]; omega

theorem outside_price (hd : 8 ≤ d) (H : Hub L s o) (F : Routing L s f) (ij : i ≠ j)
    (a : i ≠ s) :
    spend L s f i j + Xij L i j + stake L s 1 i j ≤
      d*Xij L i j + 2*votes s f i j + excess L s * stake L s 2 i j := by
  have g := budget_limit L s f i j
  by_cases c : Xij L i j=1
  · have u := (unit_centre H c).resolve_left a
    subst j; rw [stake_centre a,spend,seen,c,ite_eq_left rfl,ite_eq_right (by decide),want,
      ite_eq_right a,ite_eq_left (.inr rfl)]
    rw [c,show rate 1=0 by decide,Nat.mul_zero] at g
    omega
  have z : stake L s 1 i j = 0 := by
    by_cases b : j=s
    · subst j; rw [stake_centre a,ite_eq_right c]
    exact stake_blank a b L 1
  rw [z,Nat.add_zero]
  by_cases p : 4 ≤ Xij L i j
  · have := (heavy_spend (by omega) F ij p).2; omega
  by_cases x : Xij L i j=2
  · by_cases b : j=s
    · subst j
      have := (two_centre H F a x).1
      rw [stake_centre a,x,ite_eq_left rfl,Nat.mul_one]
      unfold excess; omega
    have := two_blank H F ij x a b; rw [x]; omega
  rcases (show Xij L i j=0 ∨ Xij L i j=3 by omega) with t|t
  · rw [t,show rate 0=0 by decide,Nat.mul_zero] at g
    rw [spend,seen,t,ite_eq_left rfl]; omega
  have r : seen L s i j ≤ 8 := by unfold seen want; grind
  rw [t,show rate 3=2 by decide] at g
  rw [spend,t]; omega

end Ternary.Nuthatch
