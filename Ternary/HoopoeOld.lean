import Ternary.GreylagBlocks
import Ternary.ValeFloor

/-! Track the coordinates surviving a fixed or free cut. -/
namespace Ternary.Hoopoe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

/-- The old coordinate corresponding to a residual coordinate. -/
def old : {d : Nat} → Fin (d+1) → Fin d → Fin (d+1)
  | 0, _, j => Fin.elim0 j
  | _+1, i, j => Fin.cases j.succ
      (fun i => Fin.cases 0 (fun k => (old i k).succ) j) i

theorem succ_not_zero (i : Fin d) : i.succ ≠ (0 : Fin (d+1)) := by
  intro h
  have : i.val+1 = 0 := congrArg Fin.val h
  omega

theorem zero_not_succ (i : Fin d) : (0 : Fin (d+1)) ≠ i.succ :=
  Ne.symm (succ_not_zero i)

theorem old_inj (i : Fin (d+1)) (j k : Fin d)
    (h : old i j=old i k) : j=k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simpa [old] using h
    | succ i =>
      cases j using Fin.cases <;> cases k using Fin.cases <;>
        simp [old,succ_not_zero,zero_not_succ] at h ⊢
      exact ih _ _ _ h

theorem old_ne (i : Fin (d+1)) (j : Fin d) : old i j≠i := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [old,succ_not_zero]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [old,zero_not_succ]
      | succ j => simpa [old] using ih i j

theorem old_box (b : Box (d+1)) (i : Fin (d+1)) (j : Fin d) :
    axis (shrink b i) j = axis b (old i j) := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ih b.2 i j

theorem old_window (x : Window d) (i : Fin (d+1)) (u : Cut) (j : Fin d) :
    axis (extendAt x i u) (old i j) = axis x j := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ih x.2 i j

theorem at_star (x : Window d) (i : Fin (d+1)) :
    axis (KiteFace.star i x) i = none := by
  unfold KiteFace.star
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih x.2 i

end Ternary.Hoopoe
