import Ternary.TidePressure

/-! An unrestricted sufficient condition in terms of the average
singleton frequency seen by each individual occurrence. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

theorem filled (p : FlareCut.Balanced A) (a : BalancedRows A) (h : Fills A M) :
    2^d+1 ≤ A.length+M.length+total M bonus := by
  have t := price p h
  have y := estimate a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  omega

theorem palette (p : FlareCut.Balanced A) (a : BalancedRows A) (h : Fills A M)
    {r : Nat} (w : Sail.Palette M r) : 2^d+1 ≤ A.length+M.length+r := by
  have := filled p a h;have := Sail.cap w;omega

theorem floor (h : Mixed A M) (a : BalancedRows A) : 2^d ≤ A.length+M.length := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have := palette p a (fills h) (Sail.one h);omega

theorem strict (h : Double A) (a : BalancedRows A) : 2^d+1 ≤ A.length := by
  have m : Mixed A [] := fun x => by rw [h x];rfl
  have := filled (A:=A) (fun x => by rw [h x]) a (fills m)
  simpa using this

theorem countUnit {A : List (Box (d+1))} (i : Fin (d+1)) :
    total A (fun b => unit (axis b i))=total A (HaloAxis.flag i) := by
  apply congrArg (total A);funext b
  unfold HaloAxis.flag
  have y (s : Side) : unit s=2-size s := by
    cases s <;> rename_i v <;> revert v <;> decide
  exact y _

theorem nine {A : List (Box (d+1))}
    (a : ∀ i, total A (HaloAxis.flag i) ≤ 9) : BalancedRows A :=
  localNine (fun i => by rw [countUnit];exact a i)

end Ternary.Tide
