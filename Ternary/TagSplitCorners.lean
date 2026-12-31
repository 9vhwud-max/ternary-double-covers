import Ternary.TagReductionMixed

/-! A three-point comparison realizes a common Boolean argument. -/
namespace Ternary.TagSplit
open Cycle Lift
set_option maxHeartbeats 7980000
set_option maxRecDepth 7986

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
/-- A common disagreement always exists on the ternary alphabet. -/
theorem avoid (w t : Colors d) :
    ∃ r : Colors d, ∀ i, r i≠w i ∧ r i≠t i := by
  have e (i : Fin d) := Rosejay.third (w i) (t i)
  exact ⟨fun i => Classical.choose (e i),fun i => Classical.choose_spec (e i)⟩

theorem corners (w t : Colors d) (z : Bits d) :
    ∃ x y r : Colors d, observe w x=z ∧ observe t y=z ∧
      observe t x=observe t r ∧ observe w y=observe w r := by
  obtain ⟨b,k⟩ := avoid w t
  let x : Colors d := fun i => if z i then w i else b i
  let y : Colors d := fun i => if z i then t i else b i
  let r : Colors d := fun i => if z i ∧ w i=t i then w i else b i
  refine ⟨x,y,r,?_,?_,?_,?_⟩
  · funext i
    cases h : z i <;> simp [observe,x,h,(k i).1]
  · funext i
    cases h : z i <;> simp [observe,y,h,(k i).2]
  · funext i
    cases h : z i <;> by_cases u : w i=t i <;> simp [observe,x,r,h,u,(k i).2]
  funext i
  by_cases u : w i=t i
  · cases h : z i <;> simp [observe,y,r,h,u]
  cases h : z i <;> simp [observe,y,r,h,u,Ne.symm u,(k i).1]

end Ternary.TagSplit
