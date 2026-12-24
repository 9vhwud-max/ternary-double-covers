import Ternary.PetrelBudget

/-! Compensate the exceptional children jointly, not separately on the two axes. -/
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


theorem child_price (h : Double B) (a : C B 0≤5) :
    C B 0=0 ∧ 36≤price B ∧ 29≤premium B ∨
    C B 0=2 ∧ 30≤price B+6*weak B ∧ 22≤premium B+4*weak B ∨
    C B 0=4 ∧ 15≤price B ∧ 11≤premium B := by
  have t := low_mod h
  by_cases e : C B 0=0
  · exact .inl ⟨e,(free h e).1,(free h e).2.1⟩
  by_cases u : C B 0=2
  · exact .inr (.inl ⟨u,low_two h u⟩)
  have f : C B 0=4 := by omega
  exact .inr (.inr ⟨f,low_four h f⟩)

theorem centre_price (h : Double A) (a : C A 0=0) (z : Xi A u₀≤3) :
    108≤lineSum A price u₀+6*Xi A u₀+6*lineSum A weak u₀ ∧
    87≤lineSum A premium u₀+7*Xi A u₀+4*lineSum A weak u₀ := by
  have c (v : Z) :
      36≤price (restrictList A u₀ v)+3*C (restrictList A u₀ v) 0+
        6*weak (restrictList A u₀ v) ∧
      58≤2*premium (restrictList A u₀ v)+7*C (restrictList A u₀ v) 0+
        8*weak (restrictList A u₀ v) := by
    have p := one_cut A u₀ v
    have := child_price (restrict_double h u₀ v) (by omega)
    omega
  have k := Quail.vacancies A u₀
  have := c 0; have := c 1; have := c 2
  simp only [lineSum,sum3] at k ⊢; omega

theorem twin_prices (h : Double A) (a : C A 0=0)
    (rs : r₀≠s₀) (u : Xi A r₀=2) (v : Xi A s₀=3)
    (p : ∀ i, i≠r₀ → i≠s₀ → Xi A i=0) (m : Nat)
    (q : lineSum A weak r₀+lineSum A weak s₀≤m) :
    618≤sumCuts price A+6*m ∧ 487≤sumCuts premium A+4*m := by
  have z (i) (ir : i≠r₀) (is' : i≠s₀) := blank_row h a (p i ir is')
  have x := off_two (lineSum A price) rs (fun i ir is' => (z i ir is').1)
  have y := off_two (lineSum A premium) rs (fun i ir is' => (z i ir is').2)
  have := centre_price h a (u₀:=r₀) (by omega)
  have := centre_price h a (u₀:=s₀) (by omega)
  change 618≤sumI (lineSum A price)+6*m ∧ 487≤sumI (lineSum A premium)+4*m
  omega

end Ternary.Petrel
