import Ternary.PrimulaCornersCorner

/-! Separate full depth from strictly smaller depths. -/
namespace Ternary.PrimulaCorners
open Cycle Lift
set_option maxHeartbeats 23610000
set_option maxRecDepth 23616

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
theorem away (x : Point d) (v : depth x<d) : tally (corner d) x=0 := by
  simp [corner_count,Nat.ne_of_lt v]

def high : (d : Nat) → Point d
  | 0 => ()
  | n+1 => (2,high n)

theorem top (d : Nat) : depth (high d)=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [high,depth,ih]

end Ternary.PrimulaCorners
