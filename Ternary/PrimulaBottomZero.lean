import Ternary.PrimulaForcedAttain

/-! In zero dimensions both occurrences are needed. -/
namespace Ternary.PrimulaBottom
open Cycle Lift
set_option maxHeartbeats 23820000
set_option maxRecDepth 23826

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
open PrimulaTaller
open PrimulaPad
open PrimulaFormula
open PrimulaCost
open PrimulaConstruct
open PrimulaOptimum
open PrimulaForced
theorem zero {U V : List (Box 0)} (h : Double (U++V)) (e : Synced U V) :
    (U++V).length=2 := (rail h e).2

end Ternary.PrimulaBottom
