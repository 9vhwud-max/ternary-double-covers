import Ternary.MaskPressLoad

/-! A unit shortfall forces eight units on one box or six on each of two. -/
namespace Ternary.MaskPress
open Cycle Lift
set_option maxHeartbeats 9190000
set_option maxRecDepth 9196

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
open MaskPath (pairCost)
open MaskValue (excess risk gain)
theorem necessary {L : List (Box d)} (h : Double L) (u : L.length<2^d) (e : Colors d) :
    (∃ c∈L, Load 8 L e c) ∨ Two L e := by
  have w := MaskValue.account h e
  have s : 4≤gather L (excess L e) := show 4≤risk L e by omega
  obtain ⟨c,m,p⟩ := MaskGrid.pick (show 0<gather L (excess L e) by omega)
  by_cases v : 8≤burden L e c
  · exact Or.inl ⟨c,m,heavy (by decide) v⟩
  right
  obtain ⟨l,r,k⟩ := List.append_of_mem m
  refine ⟨l,r,c,k,six p,?_⟩
  have z : gather L (excess L e)=excess L e c+gather (l++r) (excess L e) := by
    let f := excess L e
    change gather L f=f c+gather (l++r) f
    conv => lhs; rw [show gather L f=gather (l++c::r) f from congrArg (fun A => gather A f) k]
    simp only [gather,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  have a : excess L e c≤3 := by unfold excess; omega
  obtain ⟨b,n,g⟩ := MaskGrid.pick (show 0<gather (l++r) (excess L e) by omega)
  exact ⟨b,n,six g⟩

theorem sufficient {L : List (Box d)} (h : Double L) {e : Colors d}
    (k : ∀ c∈L, ¬ Load 8 L e c) (t : ¬ Two L e) : 2^d≤L.length := by
  apply Nat.le_of_not_gt
  intro v
  obtain ⟨c,n,a⟩ := (necessary h v e).resolve_right t
  exact k c n a

end Ternary.MaskPress
