import Ternary.BowerbirdUnique

/-! In five dimensions any two distinct active panels miss a common axis. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

variable {U : List (List (Box 5))} {D E : List (Box 5)}
  {i j k : Fin 5} {w : Nat}

theorem rest : ∀ i j k : Fin 5, j≠i → k≠i → j≠k →
    ∃ r s : Fin 5, r≠i ∧ s≠i ∧ r≠s ∧ (∀ t, t=i ∨ t=j ∨ t=k ∨ t=r ∨ t=s) := by
  decide +kernel

theorem endpoints (p : Fan D i) :
    ∃ j k r s, broad D i j ∧ broad D i k ∧ r≠i ∧ s≠i ∧ r≠s ∧
      ∀ t, t=i ∨ t=j ∨ t=k ∨ t=r ∨ t=s := by
  obtain ⟨j,k,z,a,b⟩ := p
  have u : j≠i := by rintro rfl;exact Raven.never_loop _ _ a
  have v : k≠i := by rintro rfl;exact Raven.never_loop _ _ b
  obtain ⟨r,s,q⟩ := rest i j k u v z
  exact ⟨j,k,r,s,a,b,q⟩

theorem near_five (p : Fan D i) : Near D i := by
  obtain ⟨j,k,r,s,a,b,_,_,_,u⟩ := endpoints p
  refine ⟨p,r,s,fun t => ?_⟩
  rcases u t with e|rfl|rfl|v
  · exact .inl e
  · exact .inr (.inl a)
  · exact .inr (.inl b)
  exact .inr (.inr v)

def Dense (U : List (List (Box 5))) (i : Fin 5) (w : Nat) :=
  2≤w ∧ ∀ j, j≠i → w≤reach U i j

theorem find_ray (p : Dense U i w) (a : j≠i) :
    ∃ C∈U, Fan C i ∧ broad C i j := by
  apply Classical.byContradiction;intro u
  have b : reach U i j≤total U (fun _ => 0) := by
    apply total_le
    intro C m
    rw [ray,ite_eq_right (show ¬(Fan C i ∧ broad C i j) from fun e => u ⟨C,m,e⟩)]
    exact Nat.le_refl _
  have := p.2 _ a;have := p.1
  rw [total_const,Nat.zero_mul] at b
  omega

theorem no_union (h : Regular U) (p : Dense U i w) (a : D∈U) (b : E∈U)
    (r : Fan D i) (s : Fan E i) : ¬Joint D E i := by
  intro j
  have z := no_contact h a b (near_five r) (near_five s) j
  subst E
  obtain ⟨x,_,_,t,_⟩ := s
  have e : x≠i := by rintro rfl;exact Raven.never_loop _ _ t
  have u (C) (_ : C∈U) (_ : Near C i) : Joint D C i := by
    intro y
    rcases j y with k|l|l
    · exact .inl k
    · exact .inr (.inl l)
    exact .inr (.inl l)
  have := unique h a (near_five r) u (fun _ _ => near_five) x
  have := p.2 _ e;have := p.1
  omega

end Ternary.Bowerbird
