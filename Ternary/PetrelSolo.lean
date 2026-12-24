import Ternary.PetrelCommon

/-! The five-line centre cannot have a weak section on the ten-pair face. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem solo_edge (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=10)
    (z : Xi A s₀=5) (p : ∀ i, i≠s₀ → Xi A i=0) (i : Fin 6) (is' : i≠s₀) :
    Xij A s₀ i≤2 := by
  have r (j : Fin 6) : 2*quiet A j≤sumI (tax A j) := by
    by_cases t : j=s₀
    · simp [t,quiet,z]
    rw [quiet,ite_eq_left (p j t)]
    exact pay_row h a b (p j t)
  have d (j : Fin 6) : 2*quiet A j+2*(if j=s₀ then 1 else 0)=2 := by
    by_cases t : j=s₀
    · simp [t,quiet,z]
    simp [quiet,p j t,t]
  have e := congrArg sumI (funext d)
  rw [sumI_add,sumI_mul 2 (fun j => if j=s₀ then 1 else 0),sumI_delta,Wagtail.p_one] at e
  have q := (fund A (fun j => 2*quiet A j) (tax A) r (tax_pair h)).2 (by omega)
  have u := sumI_ge (tax A i) s₀
  rw [q.1,quiet,ite_eq_left (p i is'),show tax A i s₀=Xij A i s₀ by simp [tax,p i is',z]] at u
  rw [Xij_symm]; exact u

theorem solo_weak (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=10)
    (z : Xi A s₀=5) (p : ∀ i, i≠s₀ → Xi A i=0) (v : Z) :
    weak (restrictList A s₀ v)=0 := by
  let B := restrictList A s₀ v
  by_cases t : weak B=1
  · have k (j) : Xi B j=0 := by
      obtain ⟨i,e,d⟩ := Birch.pull s₀ j
      have r := Y_cap A s₀ i e v
      rw [Zinc.one_eq A v e d,p i e.symm] at r
      have := solo_edge h a b c z p i e.symm
      have t' : Xi B j=0 ∨ 3≤Xi B j := weak_column (restrict_double h s₀ v) t j
      change Xi B j≤_ at r
      omega
    have q := sum_Xi B
    rw [funext k,sumI_zero] at q
    unfold weak at t; split at t <;> omega
  change weak B=0
  unfold weak at t ⊢; split at t
  · exact (t rfl).elim
  · next e => rw [ite_eq_right e]

theorem solo_prices (h : Double A) (a : C A 0=0) (b : C A 1=5) (c : C A 2=10)
    (z : Xi A s₀=5) (p : ∀ i, i≠s₀ → Xi A i=0) :
    600≤sumCuts price A ∧ 475≤sumCuts premium A := by
  have u (v : Z) :
      (C (restrictList A s₀ v) 0=0 ∧ 36≤price (restrictList A s₀ v) ∧
        29≤premium (restrictList A s₀ v)) ∨
      (C (restrictList A s₀ v) 0=2 ∧ 30≤price (restrictList A s₀ v) ∧
        22≤premium (restrictList A s₀ v)) ∨
      (C (restrictList A s₀ v) 0=4 ∧ 15≤price (restrictList A s₀ v) ∧
        11≤premium (restrictList A s₀ v)) := by
    have t := child_price (restrict_double h s₀ v) (by have := one_cut A s₀ v; omega)
    simpa only [solo_weak h a b c z p,Nat.mul_zero,Nat.add_zero] using t
  have e : 60≤lineSum A price s₀ ∧ 44≤lineSum A premium s₀ := by
    have k := Quail.vacancies A s₀; rw [a,z] at k
    have := u 0; have := u 1; have := u 2
    simp only [lineSum,sum3] at k ⊢; omega
  have x (i : Fin 6) : 108≤lineSum A price i+48*(if i=s₀ then 1 else 0) := by
    by_cases t : i=s₀
    · subst i; rw [ite_eq_left rfl]; omega
    have := blank_row h a (p i t); omega
  have y (i : Fin 6) : 87≤lineSum A premium i+43*(if i=s₀ then 1 else 0) := by
    by_cases t : i=s₀
    · subst i; rw [ite_eq_left rfl]; omega
    have := blank_row h a (p i t); omega
  have f := sumI_mono x; have g := sumI_mono y
  rw [Wagtail.p_one,sumI_add,sumI_mul,sumI_delta] at f g
  change 600≤sumI (lineSum A price) ∧ 475≤sumI (lineSum A premium)
  omega

end Ternary.Petrel
