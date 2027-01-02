import Ternary.HyacinthNeighbourDelete

/-! A positive row misses its own occurrence in the active list. -/
namespace Ternary.HyacinthParticipants
open Cycle Lift
set_option maxHeartbeats 18370000
set_option maxRecDepth 18376

open Lower Chart
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
variable {α : Type} {L U : List α} {G : α → α → Bool} {b c : α}
variable {m q : Nat}
open HyacinthRow
open HyacinthNeighbour
theorem missing (s : Simple G) (h : b∈L) (p : 0<deg G L b) :
    deg G L b+1≤(vertices G L).length := by
  have k := GentianBalance.absent (G b) (member.mpr ⟨h,p⟩) (s.1 b)
  rw [unchanged s h] at k
  exact k

end Ternary.HyacinthParticipants
