import Ternary.SereinDualPoint

/-! Counting images of injective parameterizations. -/
namespace Ternary.SereinDual
open Cycle Lift
set_option maxHeartbeats 11290000
set_option maxRecDepth 11296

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
theorem span (t : Frame U) :
    total (columns d) (fun v => bit (Hit U v))=N k := by
  simp only [←image U (SereinEntry.inj t)]
  rw [flip_sum]
  simp only [delta,total_const,group_size,Nat.one_mul,N]

theorem clash (q : Probe P) (t : Frame U) (g : Good P U) :
    total (columns d) (fun v => bit (Hit (fun b => P (U b)) (P v))*bit (Orth U v))=
    total (columns d) (fun v => bit (P v=zeroG n)) := by
  rw [←SereinTail.collisions q t g]
  apply agree
  intro v
  rw [←image _ (SereinTail.inj q t.1 g),Nat.mul_comm,←total_scale]
  apply agree
  intro b
  exact Nat.mul_comm _ _

end Ternary.SereinDual
