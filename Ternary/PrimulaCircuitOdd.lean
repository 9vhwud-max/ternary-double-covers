import Ternary.PrimulaPathsNumber

/-! Twisted closure misses only the distinguished corner. -/
namespace Ternary.PrimulaCircuit
open Cycle Lift
set_option maxHeartbeats 23660000
set_option maxRecDepth 23666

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
theorem twisted_count (x : Point d) :
    tally (paths d false true) x+tally (paths d true true) x+tally (corner d) x=1 := by
  rw [(PrimulaSingle.count _ _).2,(PrimulaSingle.count _ _).2]
  exact twisted x

end Ternary.PrimulaCircuit
