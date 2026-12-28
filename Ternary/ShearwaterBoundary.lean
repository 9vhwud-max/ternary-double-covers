import Ternary.ShearwaterEscape
import Ternary.TiliaFirst

/-! Sharpness for the parity budget, not a counterexample to covering. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem barrier :
    ∃ C : List (Box 7), Elm.Pure C ∧ Twice C ∧ C.length=13 ∧
      CometCore.weight C=1696 ∧ ¬ReadyGroup C := by
  obtain ⟨L,p,h,n,m,_⟩ := Tilia.first
  have e : CometCore.weight L=1696 := by
    rw [CometCore.weight,funext (Greylag.same_bit h)]
    exact m
  refine ⟨L,p,h,n,e,fun g => ?_⟩
  have t := g.1
  rw [n,e] at t;omega

end Ternary.Shearwater
