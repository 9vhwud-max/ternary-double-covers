import Ternary.SereinBalanceScale

/-! Exact scaled counts of admissible and successful rows. -/
namespace Ternary.SereinBalance
open Cycle Lift
set_option maxHeartbeats 11320000
set_option maxRecDepth 11326

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {r : Nat}
open SereinEntry (Linear Free Iso Orth Frame)
variable {U : G k → V (n+1)} {P : V (n+1) → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
open SereinAverage (adv)
theorem count (t : Frame U) (h : k+r=n) :
    mass U=room r*N k := by
  unfold room
  apply normalize h
  rw [Nat.one_mul,SereinCount.cost t]

theorem save (q : Probe P) (t : Frame U) (g : Good P U)
    (h : k+r=n) (z : lost P=4*N n) :
    kept P U=gain r*N k := by
  unfold gain
  apply normalize h
  rw [show 4*N r*N k=lost P by rw [z,←h]; unfold N; rw [Nat.pow_add]; ac_rfl]
  exact SereinCount.price q t g

theorem positive (t : Frame U) (h : k+r=n) : 0<mass U := by
  rw [count t h]
  exact Nat.mul_pos (room_pos r) (pos k)

end Ternary.SereinBalance
