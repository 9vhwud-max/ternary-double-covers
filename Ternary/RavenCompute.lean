import Ternary.RavenCliques

/-! An executable test for the directed incidence count. -/
namespace Ternary.Raven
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

/-- An executable broad-pair test. -/
def varies (A : List (Box d)) (i j : Fin d) :=
  (List.finRange 3).all fun v =>
    A.any fun b => decide (axis b i=.omitOne v) &&
      A.any fun c => decide (axis c i=.omitOne v ∧ axis c j≠axis b j)

theorem sound : varies A x y=true ↔ broad A x y := by
  simp only [varies,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h v s
    obtain ⟨b,m,k,c,n,e,u⟩ := h v (by simp)
    by_cases t : axis b y=s
    · exact ⟨c,n,e,by rw [←t];exact u⟩
    exact ⟨b,m,k,t⟩
  intro h v _
  obtain ⟨b,m,k,_⟩ := h v (.one 0)
  obtain ⟨c,n,e,u⟩ := h v (axis b y)
  exact ⟨b,m,k,c,n,e,u⟩

def score (A : List (Box d)) :=
  sumI (fun i => sumI (fun j => if varies A i j then 1 else 0))

theorem score_arcs (A : List (Box d)) : score A=arcs A := by
  simp only [score,arcs,sound]
  rfl

end Ternary.Raven
