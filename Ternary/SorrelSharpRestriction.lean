import Ternary.SorrelEnvelopeThin

/-! Counting each occurrence in two of three deletions. -/
namespace Ternary.SorrelSharp
open Cycle Lift
set_option maxHeartbeats 14720000
set_option maxRecDepth 14726

variable {a b c d : Rat} {m n j k : Nat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter Code)
open SorrelTags (Allows Sep)
open SorrelSupply (bulk bulkPos)
open SorrelBlock (decay decayPos)
open SorrelSignals (blocks)
open SorrelTruncate (avoid)
variable {α ι : Type} {w : Code ι α} {I : List α} {L : List ι}
theorem twice (L : List ι) (w : Code ι α) (i : α) :
    (L.filter (avoid w i 0)).length+(L.filter (avoid w i 1)).length+
      (L.filter (avoid w i 2)).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have q : ∀ t : Letter, t=0 ∨ t=1 ∨ t=2 := by decide
    rcases q (w x i) with t|t|t <;> simp [List.filter,avoid,t] at ih ⊢ <;> omega

theorem pay (i : α) (u : ∀ t, ((L.filter (avoid w i t)).length : Rat)≤a) :
    (L.length : Rat)≤bulk*a := by
  have z := congrArg (fun n : Nat => (n:Rat)) (twice L w i)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at z
  have r := u 0
  have s := u 1
  have p := u 2
  have k : 2*bulk=3 := by decide +kernel
  apply Rat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [←Rat.mul_assoc (2:Rat) bulk,k]
  grind

end Ternary.SorrelSharp
