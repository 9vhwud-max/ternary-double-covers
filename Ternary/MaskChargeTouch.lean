import Ternary.MaskQuietFormula

/-! One singleton separates the actual products on a meeting edge. -/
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
def Touch (e : Colors d) (i : Fin d) (b c : Box d) :=
  Wide (mask e b) ∧ coord b i=Side.omitOne (e i) ∧ coord c i=Side.one (e i) ∧
    ∀ j, j≠i → ∃ v : Hue, v≠e j ∧ (coord b j).hit v=1 ∧ (coord c j).hit v=1

theorem touch {e : Colors d} {i : Fin d} {b c : Box d} (a : Meet e i b c) :
    Touch e i b c := by
  obtain ⟨y,t⟩ := a
  obtain ⟨u,v⟩ := MaskLayout.factors t
  obtain ⟨k,r,s⟩ := MaskBridge.pair u
  refine ⟨k,MaskLink.avoid (e:=e) r i (away _ _) (of_decide_eq_true s),
    MaskFlow.single v,?_⟩
  intro j n
  refine ⟨sample e y j,away _ _,(test _ _).mp r j,?_⟩
  have g := (test _ _).mp (MaskEcho.paid v).2 j
  simpa only [edge,Larkjay.other _ _ n] using g

theorem activate {e : Colors d} {i : Fin d} {c : Box d} {y : Bits d}
    (p : coord c i=Side.one (e i)) (q : contact c (edge e y i)=1) :
    only e y i c=1 := by
  have u (w) : base e w c=0 := by
    apply (MaskShare.bit _ _).resolve_right
    intro t
    have z := (test _ _).mp t i
    simp [sample,p,Side.hit,away] at z
  rw [only,ite_eq_left (And.intro (u _) (u _))]
  exact q

end Ternary.MaskCharge
