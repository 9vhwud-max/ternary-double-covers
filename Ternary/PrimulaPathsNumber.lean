import Ternary.PrimulaPathsClose

/-! Count the walks with no extra boundary condition. -/
namespace Ternary.PrimulaPaths
open Cycle Lift
set_option maxHeartbeats 23650000
set_option maxRecDepth 23656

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
theorem number (n : Nat) : (wheel (n+1)).length=2^(n+1) := by
  rw [wheel,List.length_append,lengths,lengths,Nat.pow_succ]
  omega

end Ternary.PrimulaPaths
