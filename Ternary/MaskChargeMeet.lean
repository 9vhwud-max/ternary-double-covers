import Ternary.MaskChargeTouch

/-! A coordinatewise test suffices to reconstruct the simultaneous contact. -/
namespace Ternary.MaskCharge
open Cycle Lift
set_option maxHeartbeats 9170000
set_option maxRecDepth 9176

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
open MaskRule (tip row)
open TagLift (bonus)
open MaskEdge (Low credit quiet lowCount blank cost)
open MaskCriterion (Single)
open MaskBridge (SameOutside)
open MaskLayout (bill common Meet)
open MaskQuiet (mass)
theorem meet {e : Colors d} {i : Fin d} {b c : Box d} (a : Touch e i b c) :
    Meet e i b c := by
  classical
  obtain ⟨t,r,q,p⟩ := a
  have k (j : Fin d) : ∃ v, j≠i → (coord b j).hit (alt (e j) v)=1 ∧
        (coord c j).hit (alt (e j) v)=1 := by
    by_cases h : j=i
    · exact ⟨false,fun z => False.elim (z h)⟩
    obtain ⟨x,l,m,n⟩ := p j h
    rcases Rainjay.alternatives _ _ l with w|w
    · exact ⟨false,fun _ => w ▸ And.intro m n⟩
    exact ⟨true,fun _ => w ▸ And.intro m n⟩
  let y : Bits d := fun j => Classical.choose (k j)
  have h (j : Fin d) := Classical.choose_spec (k j)
  have w : base e y b=1 := by
    apply (test _ _).mpr
    intro j
    by_cases u : j=i
    · subst j; simp [sample,r,Side.hit,away]
    exact (h j u).1
  have v : contact c (edge e y i)=1 := by
    apply (test _ _).mpr
    intro j
    by_cases u : j=i
    · subst j; simp [edge,Larkjay.self,q,Side.hit]
    simp only [edge,Larkjay.other _ _ u]
    exact (h j u).2
  have g : mask e b i=true := by simp [mask,Reedjay.special,word,r,Amberwing.tag]
  refine ⟨y,?_⟩
  simp [bill,activate q v,spans,t,stays,w,(MaskFlow.matching w).mpr g]

end Ternary.MaskCharge
