import Ternary.ProteaMainSharp

/-! Normalize two integral weights. -/
namespace Ternary.PrimrosePowers
open Cycle Lift
set_option maxHeartbeats 23300000
set_option maxRecDepth 23306

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
theorem ratio (w : 0<a+b) : ∃ u : Rat, Scale u ∧ ((a+b : Nat) : Rat)*u=(a : Rat) := by
  have v := Rat.natCast_pos.mpr w
  have l := Rat.div_mul_cancel (a:=(a : Rat)) (Rat.ne_of_gt v)
  rw [Rat.mul_comm] at l
  refine ⟨_,⟨Rat.le_of_mul_le_mul_left ?_ v,Rat.le_of_mul_le_mul_left ?_ v⟩,l⟩
  · rw [l,Rat.mul_zero]
    exact Rat.natCast_nonneg
  · rw [l,Rat.mul_one]
    exact Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)

end Ternary.PrimrosePowers
