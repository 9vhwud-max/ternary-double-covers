import Ternary.PrimulaCoreProfile

/-! The two opposite corrections form an exact double cover. -/
namespace Ternary.PrimulaCore
open Cycle Lift
set_option maxHeartbeats 23720000
set_option maxRecDepth 23726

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
open PrimulaRing
open PrimulaCut
open PrimulaRemove
open PrimulaStock
open PrimulaHole
theorem double (d : Nat) : Double (punctured d++wheel d) := by
  intro x
  rw [count_join,tally_wheel]
  have a := patch x
  omega

theorem synced (d : Nat) : Synced (punctured d) (wheel d) :=
  sync (clan_punctured _) (wheel_clan _)

end Ternary.PrimulaCore
