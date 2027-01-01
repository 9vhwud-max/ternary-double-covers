import Ternary.SereinDropDifference

/-! Periods of the translated fibre count. -/
namespace Ternary.SereinSmall
open Cycle Lift
set_option maxHeartbeats 11420000
set_option maxRecDepth 11426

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
open SereinDrop (projected)
def Period (w : G k → Nat) (z : G k) := ∀ y, w (op y z)=w y

theorem swap (w : G k → Nat) (u v : G k) : Period (rise w u v) (op u v) := by
  intro y
  have a : op (op y (op u v)) u=op y v := by
    rw [Lapwing.sym u v,←Lapwing.assoc,Lapwing.undo]
  have b : op (op y (op u v)) v=op y u := by
    rw [←Lapwing.assoc,Lapwing.undo]
  unfold rise
  rw [a,b,Nat.add_comm]

theorem pass (w : G k → Nat) (z u v : G k) (h : Period w z) :
    Period (rise w u v) z := by
  intro y
  unfold rise
  rw [Lapwing.right_comm y z u,Lapwing.right_comm y z v,h,h]

end Ternary.SereinSmall
