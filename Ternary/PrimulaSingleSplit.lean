import Ternary.PrimulaSingleCount

/-! The terminal condition selects a unique walk. -/
namespace Ternary.PrimulaSingle
open Cycle Lift
set_option maxHeartbeats 23640000
set_option maxRecDepth 23646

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
theorem split (b : Bool) (x : Point d) :
    tally (paths d b false) x+tally (paths d (!b) true) x=1 := by
  rw [(PrimulaSingle.count _ _).1,(PrimulaSingle.count _ _).2]
  exact terminal b x

end Ternary.PrimulaSingle
