import Ternary.MaskPathWeight

/-! All activation costs are even on the actual list. -/
namespace Ternary.MaskPath
open Cycle Lift
set_option maxHeartbeats 9180000
set_option maxRecDepth 9186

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
open MaskCharge (Touch)
theorem even {M : Bits d} {i : Fin d} (p : M i=true) : ∃ k, bonus M=2*k := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine ⟨bonus (TagLift.pull M i),?_⟩
    rw [TagLift.divide M i,ite_eq_left p]

theorem twice_mass (L : List (Box d)) (e : Colors d) (i : Fin d) (c : Box d) :
    ∃ k, gather L (mass e i c)=2*k := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons b L ih =>
    obtain ⟨k,r⟩ := ih
    change ∃ t, mass e i c b+gather L (mass e i c)=2*t
    by_cases h : Meet e i b c
    · obtain ⟨j,q⟩ := even (MaskQuiet.present h)
      refine ⟨j+k,?_⟩
      rw [mass,ite_eq_left h,r,q,Nat.mul_add]
    exact ⟨k,by rw [mass,ite_eq_right h,Nat.zero_add,r]⟩

theorem even_cost (L : List (Box d)) (e : Colors d) (c : Box d) :
    ∃ k, burden L e c=2*k := by
  by_cases h : 0<burden L e c
  · obtain ⟨_,i,t⟩ := MaskCriterion.positive h
    rw [MaskQuiet.formula L t]
    exact twice_mass L e i c
  exact ⟨0,by omega⟩

end Ternary.MaskPath
