import Ternary.PrimulaSideClan

/-! Prefix a list by an admissible side. -/
namespace Ternary.PrimulaSide
open Cycle Lift
set_option maxHeartbeats 23590000
set_option maxRecDepth 23596

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
theorem lift (w : R (accepts s 0) (accepts s 1)) (h : Clan R L) :
    Clan R (front s L) := by
  intro z v
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp v
  exact ⟨w,h y t⟩

end Ternary.PrimulaSide
