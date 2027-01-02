import Ternary.HyacinthRowDegree

/-! Every neighbour is active when the anchor belongs to the list. -/
namespace Ternary.HyacinthNeighbour
open Cycle Lift
set_option maxHeartbeats 18360000
set_option maxRecDepth 18366

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
open HyacinthRow
theorem reverse (s : Simple G) (h : b∈L) (g : G b c=true) : active G L c=true :=
  decide_eq_true (incidence.mpr ⟨b,h,s.2 _ _ g⟩)

theorem both_active (s : Simple G) (h : b∈L) (k : c∈L) (g : G b c=true) :
    b∈vertices G L ∧ c∈vertices G L :=
  ⟨member.mpr ⟨h,incidence.mpr ⟨c,k,g⟩⟩,List.mem_filter.mpr ⟨k,reverse s h g⟩⟩

end Ternary.HyacinthNeighbour
