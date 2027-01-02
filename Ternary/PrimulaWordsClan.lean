import Ternary.PrimulaWordsPaths

/-! All walks are in the disagreeing class. -/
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
theorem clan_paths (d : Nat) (b w : Bool) : Clan Ne (paths d b w) := by
  induction d generalizing b w with
  | zero => exact PrimulaSide.unit _ _
  | succ d ih =>
    rw [paths_step]
    exact PrimulaSide.join (PrimulaSide.lift (bits b).1 (ih _ _))
      (PrimulaSide.lift (bits b).2 (ih _ _))

end Ternary.PrimulaWords
