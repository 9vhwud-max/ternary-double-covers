import Ternary.PrimulaCornersDepth

/-! List walks according to the parity of the number of turns. -/
namespace Ternary.PrimulaWords
open Cycle Lift
set_option maxHeartbeats 23620000
set_option maxRecDepth 23626

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
def paths : (d : Nat) → Bool → Bool → List (Box d)
  | 0,_,w => if w then [] else [()]
  | d+1,b,w => front (stay b) (paths d b w) ++
      front (turn b) (paths d (!b) (!w))

theorem paths_step (d : Nat) (b w : Bool) :
    paths (d+1) b w=front (stay b) (paths d b w) ++
      front (turn b) (paths d (!b) (!w)) := rfl

end Ternary.PrimulaWords
