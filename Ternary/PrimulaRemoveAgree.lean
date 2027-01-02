import Ternary.PrimulaCutCount

/-! Prefix the agreeing class by a complementary pair. -/
namespace Ternary.PrimulaRemove
open Cycle Lift
set_option maxHeartbeats 23690000
set_option maxRecDepth 23696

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
theorem agree (h : Clan Eq L) : Clan Eq (cut 2 L) :=
  PrimulaSide.join (PrimulaSide.lift walls.1 h) (PrimulaSide.lift walls.2 h)

end Ternary.PrimulaRemove
