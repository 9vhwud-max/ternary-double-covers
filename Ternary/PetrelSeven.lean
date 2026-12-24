import Ternary.PetrelDepth

/-! In the seven-line low-pair regime even one weak child costs too much. -/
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


structure Small (A : List (Box 6)) : Prop where
  double : Double A
  a : C A 0=0
  b : C A 1=7
  c : C A 2≤5

theorem Small.four (H : Small A) : 4≤blanks A := by
  have := Myrtle.partition A
  have x := H.a; have y := H.b; have z := H.c
  have := blank_half H.double H.a
  have := Avocet.divide H.double (by omega); omega

theorem Small.thick (H : Small A) (i) (p : 0<Xi A i) : 3≤Xi A i := by
  have x := H.a; have y := H.b; have z := H.c
  have r : ∃ j, Xi A j=0 ∧ sumI (tax A j)≤1 := by
    apply Classical.byContradiction; intro e
    have g (j) : 2*quiet A j≤sumI (tax A j) := by
      by_cases q : Xi A j=0
      · rw [quiet,ite_eq_left q]
        have : ¬sumI (tax A j)≤1 := fun u => e ⟨j,q,u⟩
        omega
      simp [quiet,q]
    have u := sumI_mono g; rw [sumI_mul] at u
    have t := H.four; unfold blanks at t
    have := tax_total H.double; omega
  obtain ⟨j,a,b⟩ := r
  have t := Avocet.narrow H.double a b
  have g := sumI_ge (Avocet.lost A) i
  unfold Avocet.lost at t g
  split at g <;> omega

theorem Small.blank_edge (H : Small A) (p : 0<Xi A r₀) (z : Xi A u₀=0) :
    Xij A r₀ u₀≤2 := by
  have a := H.a; have b := H.b; have c := H.c
  have g (j) : quiet A j≤sumI (tax A j) := by
    by_cases e : Xi A j=0
    · rw [quiet,ite_eq_left e]; have := tax_row H.double e; omega
    simp [quiet,e]
  have q := sumI_mono (f:=fun j => if j=u₀ then 0 else quiet A j)
    (g:=fun j => if j=u₀ then 0 else sumI (tax A j))
    (fun j => by split <;> first | exact Nat.le_refl _ | exact g j)
  have r := without (quiet A) u₀
  have t := without (fun j => sumI (tax A j)) u₀
  rw [show quiet A u₀=1 by simp [quiet,z]] at r
  have x := sumI_ge (tax A u₀) r₀
  rw [show tax A u₀ r₀=Xij A u₀ r₀ by simp [tax,z,Nat.ne_of_gt p],Xij_symm A u₀ r₀] at x
  have l := H.four; unfold blanks at l
  have := tax_total H.double
  omega

theorem Small.full_edge (H : Small A) (p : 0<Xi A r₀) (q : 0<Xi A s₀) (rs : r₀≠s₀) :
    Xij A r₀ s₀≤1 := by
  have a := H.a; have b := H.b; have c := H.c
  have g (j) : quiet A j≤sumI (tax A j) := by
    by_cases e : Xi A j=0
    · rw [quiet,ite_eq_left e]; have := tax_row H.double e; omega
    simp [quiet,e]
  have t := sumI_mono g
  have l := H.four; unfold blanks at l
  have := two_bank H.double rs p q
  omega

end Ternary.Petrel
