import Ternary.PrimulaRemoveAgree

/-! Prefix the disagreeing class by its own complementary pair. -/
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
theorem separate (h : Clan Ne L) : Clan Ne (cut 0 L) :=
  PrimulaSide.join (PrimulaSide.lift (by decide) h) (PrimulaSide.lift (by decide) h)

end Ternary.PrimulaRemove
