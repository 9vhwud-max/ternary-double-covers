import Ternary.SereinCountedPick

/-! The one-step price of a projected test. -/
namespace Ternary.SereinCounted
open Cycle Lift
set_option maxHeartbeats 11330000
set_option maxRecDepth 11336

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
open SereinBalance (gain room)
theorem line (q : Probe P) (t : Frame U) (h : k+r=n) (z : lost P=4*N n) :
    gain r*bit (Good P U)*mass U ≤ room r*total (columns (n+1))
      (fun v => bit (Allowed U v)*bit (Good P (adv U v))) := by
  by_cases g : Good P U
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (lower q g))
    rw [yes g,Nat.mul_one,SereinBalance.count t h,SereinBalance.save q t g h z]
    exact Nat.le_of_eq (by ac_rfl)
  rw [no g,Nat.mul_zero,Nat.zero_mul]
  exact Nat.zero_le _

end Ternary.SereinCounted
