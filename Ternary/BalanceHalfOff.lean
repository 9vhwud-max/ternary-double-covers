import Ternary.BalanceTotalEqual

/-! An unmarked letter pays both of the marked-letter charges. -/
namespace Ternary.BalanceHalf
open Cycle Lift
set_option maxHeartbeats 8230000
set_option maxRecDepth 8236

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
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (Outside)
open BalanceCost (upper)
open BalanceSupport (Mark Valid Affine marked reserve)
open BalanceParity (tallyD)
open BalanceEdges (term coeff above high high_same)
open BalanceLift (Exhausted line fee)
theorem split_charge {W : Atlas d} (g : Tables d) {E : Bits d} {e r : Colors d}
    (m : Valid E e r) (x : Colors d) (i : Fin d) (a : x i≠e i) (b : x i≠r i)
    (s : Six) :
    fee W g E e r x s i=fee W g E e r (put x i (e i)) s i+
      fee W g E e r (put x i (r i)) s i := by
  by_cases h : Mark E e r (W s) i=true
  · obtain ⟨u,v⟩ := (marked _ _ _ _ _).mp h
    have w := m i u
    simp only [fee,term,h,true_and,coeff,see_edit,self,high_same _ _ h]
    rcases v with v|v
    · simp [observe,v,a,Ne.symm w]
    simp [observe,v,b,w]
  simp [fee,term,h]

end Ternary.BalanceHalf
