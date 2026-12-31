import Ternary.MaskLayoutFace

/-! Exact joint weight of each pair of occurrences. -/
namespace Ternary.MaskQuiet
open Cycle Lift
set_option maxHeartbeats 9160000
set_option maxRecDepth 9166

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
noncomputable def mass (e : Colors d) (i : Fin d) (c b : Box d) : Nat := by
  classical
  exact if Meet e i b c then bonus (common e b c) else 0

theorem size (e : Colors d) (i : Fin d) (b c : Box d) :
    area (bill e i b c)=mass e i c b := by
  classical
  by_cases t : Meet e i b c
  · rw [mass,ite_eq_left t]
    obtain ⟨y,v⟩ := t
    rw [MaskLayout.face v,MaskLift.count]
  have g : bill e i b c=fun _ => 0 := by
    funext y
    exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun v => t ⟨y,v⟩)
  simp [mass,t,g,Marshjay.const]

theorem present {e : Colors d} {i : Fin d} {b c : Box d} (p : Meet e i b c) :
    common e b c i=true := by
  obtain ⟨y,h⟩ := p
  obtain ⟨m,n⟩ := MaskLayout.factors h
  have t := (MaskBridge.pair m).2.2
  have u : mask e c i=true := by
    simp [mask,Reedjay.special,word,MaskFlow.single n,Amberwing.tag]
  simp [common,t,u]

end Ternary.MaskQuiet
