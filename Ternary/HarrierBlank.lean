import Ternary.HarrierEdges

/-! Two point-free letters prevent a unit edge; an isolated centre cannot pay for both. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {n : Nat} {A : List (Box (n+1))} {r t u' : Fin (n+1)} {p q : Fin n}


theorem no_one (h : Double L) (a : C L 0 ≤ 2) (hi : Xi L i=0) (hj : Xi L j=0)
    (ij : i≠j) : Xij L i j ≠ 1 := by
  intro e
  have r (v : Z) : 2*Y L i j v ≤ sources L i v := by
    have q := child_cost h i v
    have := Y_cap L i j ij v
    by_cases z : sources L i v=0
    · have := q.2.2 z j; omega
    omega
  have s := source_sum L i; rw [hi] at s
  have t := Y_sum L i j ij
  have := r 0; have := r 1; have := r 2
  unfold sum3 at s t; omega

theorem needs (h : Double L) (a : C L 0≤2) (b : C L 1≤3)
    (hi : Xi L i=0) (is' : i≠s) (z : Xij L i s=0) :
    ∃ j, i≠j ∧ j≠s ∧ shout L i j := by
  have l := sumI_ge (Xi L) s; rw [sum_Xi] at l
  have r : ∃ v, sources L i v=0 ∧ Y L i s v < 3 := by
    apply Classical.byContradiction; intro e
    have c (v : Z) : 6 ≤ 3*sources L i v + 2*Y L i s v := by
      have := (child_cost h i v).2.1
      by_cases y : sources L i v=0
      · have n : ¬Y L i s v<3 := fun q => e ⟨v,y,q⟩
        omega
      omega
    have q := Y_sum L i s is'
    have w := source_sum L i
    have := c 0; have := c 1; have := c 2
    unfold sum3 at q w; omega
  obtain ⟨v,g,t⟩ := r
  obtain ⟨j,ij,p⟩ := Avocet.shout_at h g
  have js : j≠s := by intro e; subst j; omega
  exact ⟨j,ij,js,v,g,p⟩

theorem Core.isolated (H : Core L) (mn : Xij L i j=4) (D : Distinct i j k)
    (v : Z) : edge L i j k v=0 := by
  obtain ⟨t,_,_,rest⟩ := H.mate j
  have b := Xij_symm L i j
  have it : i=t := by
    by_cases q : i=t
    · exact q
    have := rest i q; omega
  subst t
  have s := edge_sum L D
  have z : count L i j k=0 := by
    by_cases q : count L i j k=0
    · exact q
    have := (H.rigid D (by omega)).1.a; omega
  have := rest k D.2.1.symm
  have := sum3ge (edge L i j k) v
  omega

end Ternary.Harrier
