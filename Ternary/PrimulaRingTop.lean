import Ternary.PrimulaRingOutside

/-! The all-special word carries both states. -/
namespace Ternary.PrimulaRing
open Cycle Lift
set_option maxHeartbeats 23670000
set_option maxRecDepth 23676

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
open PrimulaSolid
open PrimulaSingle
open PrimulaPaths
open PrimulaCircuit
theorem center (x : Point d) (h : depth x=d) : tally (wheel d) x=2 := by
  simp [tally_wheel,corner_count,h]

theorem at_top (d : Nat) : tally (wheel d) (high d)=2 :=
  center _ (top _)

end Ternary.PrimulaRing
