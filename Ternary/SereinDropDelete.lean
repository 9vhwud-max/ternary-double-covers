import Ternary.SereinTableRealize

/-! Projection of the actual table with one column removed. -/
namespace Ternary.SereinDrop
open Cycle Lift
set_option maxHeartbeats 11410000
set_option maxRecDepth 11416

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
open SereinTable (rows)
def projected (T : Data k d) (x : Point d) (b : G k) :=
  SereinPair.stripe x (rows T b)

theorem drop (i : Fin (d+1)) (T : Data k (d+1)) (b : G k) :
    SereinRemove.delete i (rows T b)=rows (shrink T i) b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrArg (SereinPair.join (dot b T.1.1) (dot b T.1.2)) (ih j T.2)

theorem at_line (i : Fin (d+1)) (x : Point d) (T : Data k (d+1)) (b : G k) :
    SereinChoice.linesAt d i x (rows T b)=projected (shrink T i) x b := by
  rw [SereinChoice.linesAt,drop]
  rfl

end Ternary.SereinDrop
