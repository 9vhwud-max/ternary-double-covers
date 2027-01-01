import Ternary.SereinRemovePad

/-! Padding is adjoint to deletion on word pairs. -/
namespace Ternary.SereinRemove
open Cycle Lift
set_option maxHeartbeats 11380000
set_option maxRecDepth 11386

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
theorem adjoint (i : Fin (d+1)) (b : G d) (v : G (d+1)) :
    dot (pad i b) v=dot b (shrink v i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      change (false ^^ dot b v.2)=dot b v.2
      exact (show ∀ a : Bool, (false ^^ a)=a by decide) _
    | succ j =>
      change ((b.1 && v.1) ^^ dot (pad j b.2) v.2)=
        ((b.1 && v.1) ^^ dot b.2 (shrink v.2 j))
      rw [ih]

def delete (i : Fin (d+1)) (v : V (d+1)) : V d := (shrink v.1 i,shrink v.2 i)
def insert (i : Fin (d+1)) (v : V d) : V (d+1) := (pad i v.1,pad i v.2)

theorem back (i : Fin (d+1)) (v : V d) : delete i (insert i v)=v := by
  simp [delete,insert,undo]

theorem dual (i : Fin (d+1)) (u : V d) (v : V (d+1)) :
    form (insert i u) v=form u (delete i v) := by
  simp [form,insert,delete,adjoint]

end Ternary.SereinRemove
