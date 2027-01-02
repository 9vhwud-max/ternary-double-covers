import Ternary.PrimulaListsBits

/-! Count the unique all-special corner by a single box. -/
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
def corner (d : Nat) := solid (.one 2) d

theorem corner_count (x : Point d) :
    tally (corner d) x=if depth x=d then 1 else 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tally (front (.one 2) (corner d)) x = _
    rw [count_front,ih,depth]
    have v := height x.2
    by_cases a : x.1=2
    · simp [a,Side.hit]
    simp [a,Side.hit,show depth x.2≠d+1 by omega]

end Ternary.PrimulaCorners
