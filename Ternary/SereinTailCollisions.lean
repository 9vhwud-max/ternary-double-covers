import Ternary.SereinTailProbe

/-! An exact count of dependent projections compatible with orthogonality. -/
namespace Ternary.SereinTail
open Cycle Lift
set_option maxHeartbeats 11280000
set_option maxRecDepth 11286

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
theorem shift (q : Probe P) (l : Iso U) (b : G k) :
    total (columns d) (fun v => bit (P v=P (U b))*bit (Orth U v))=
    total (columns d) (fun v => bit (P v=zeroG n)*bit (Orth U v)) := by
  rw [←SereinForm.translate (fun v => bit (P v=zeroG n)*bit (Orth U v)) (U b)]
  apply agree
  intro v
  rw [q.add,SereinWord.cancel,SereinEntry.same l]

theorem collisions (q : Probe P) (t : Frame U) (g : Good P U) :
    total (columns d) (fun v => total (group k)
      (fun b => bit (P v=P (U b))*bit (Orth U v)))=
    total (columns d) (fun v => bit (P v=zeroG n)) := by
  rw [flip_sum]
  simp only [shift q t.2.2,total_const,group_size]
  rw [Nat.mul_comm,fibre q t.1 g]

end Ternary.SereinTail
