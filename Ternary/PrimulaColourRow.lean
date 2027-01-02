import Ternary.PrimroseEdgeEdge

/-! Record a common relation between ordinary answers. -/
namespace Ternary.PrimulaColour
open Cycle Lift
set_option maxHeartbeats 23580000
set_option maxRecDepth 23586

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
def row (R : Bool → Bool → Prop) : {d : Nat} → Box d → Prop
  | 0,_ => True
  | _+1,z => R (accepts z.1 0) (accepts z.1 1) ∧ row R z.2

theorem pair (s : Side) (z : Box d) :
    row R (d:=d+1) (s,z) ↔ R (accepts s 0) (accepts s 1) ∧ row R z := Iff.rfl

end Ternary.PrimulaColour
