import Ternary.GreenshankPeaks

/-! Independent peaks can be strictly larger than the best common point. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}

def pile (v : Fin 3) : List (Box 1) :=
  List.replicate 4 (.omitOne v,())

def exampleGroups : List (List (Box 1)) := [pile 0,pile 1,pile 2]

theorem different :
    total exampleGroups height=6 ∧
    (∀ i : Fin 3, total exampleGroups (fun C => tally (d:=1) C (i,())/2)=4) := by
  decide

theorem passes : Test exampleGroups [(.one 0,())] 1 := by
  rintro ⟨w,⟨⟩⟩ h
  cases w with
  | none => decide
  | some i => simp [Eligible,Fulmar.stars] at h

end Ternary.Greenshank
