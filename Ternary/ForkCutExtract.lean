import Ternary.ForkBoardTiles

/-! The chosen occurrence and a partition of what remains. -/
namespace Ternary.ForkCut
open Cycle Lift
set_option maxHeartbeats 9220000
set_option maxRecDepth 9226

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
def Extract (L : List (Box t)) (a : Box t) :=
  ∃ R : List (Box t), 1+R.length=L.length ∧ ∀ x, tally L x=hit a x+tally R x

theorem single (a : Box t) : Extract [a] a := by
  refine ⟨[],rfl,fun x => ?_⟩
  rfl

theorem any {a : Box t} {L : List (Box t)} (h : a∈L) : Extract L a := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem h
  refine ⟨U++V,by simp only [List.length_append,List.length_cons]; omega,?_⟩
  intro x
  simp only [tally,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
  omega

theorem outside (L : List (Box t)) (a : Box t) (h : Extract L a) :
    ∀ x, hit a x≤tally L x := by
  obtain ⟨R,_,p⟩ := h
  intro x; rw [p]
  exact Nat.le_add_right _ _

end Ternary.ForkCut
