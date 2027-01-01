import Ternary.SereinSpreadFibres

/-! Padding a deleted coordinate with zero. -/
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
def pad : {d : Nat} → Fin (d+1) → G d → G (d+1)
  | 0,_,_ => (false,())
  | _+1,i,b => Fin.cases (false,b) (fun j => (b.1,pad j b.2)) i

theorem start (b : G d) : pad 0 b=(false,b) := by cases d <;> rfl

theorem undo (i : Fin (d+1)) (b : G d) : shrink (pad i b) i=b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Prod.ext rfl (ih j b.2)

theorem zero (i : Fin (d+1)) : shrink (zeroG (d+1)) i=zeroG d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Prod.ext rfl (ih j)

theorem add (i : Fin (d+1)) (a b : G (d+1)) :
    shrink (op a b) i=op (shrink a i) (shrink b i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Prod.ext rfl (ih j a.2 b.2)

end Ternary.SereinRemove
