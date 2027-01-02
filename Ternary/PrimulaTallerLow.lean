import Ternary.PrimulaGuardExact

/-! Puncturing leaves every shallower point covered. -/
namespace Ternary.PrimulaTaller
open Cycle Lift
set_option maxHeartbeats 23750000
set_option maxRecDepth 23756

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
open PrimulaCore
open PrimulaAdd
open PrimulaGuard
theorem low (x : Point d) (v : depth x<d) : 0<tally (punctured d) x := by
  have w := patch x
  rw [away x v] at w
  omega

end Ternary.PrimulaTaller
