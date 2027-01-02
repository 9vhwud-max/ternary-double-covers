import Ternary.PrimulaWordsClan

/-! The two turn parities are equinumerous in every positive length. -/
namespace Ternary.PrimulaSolid
open Cycle Lift
set_option maxHeartbeats 23630000
set_option maxRecDepth 23636

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
theorem lengths (n : Nat) (b w : Bool) : (paths (n+1) b w).length=2^n := by
  induction n generalizing b w with
  | zero => cases w <;> rfl
  | succ n ih =>
    rw [paths_step,List.length_append,len_front,len_front,ih,ih,Nat.pow_succ]
    omega

end Ternary.PrimulaSolid
