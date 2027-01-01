import Ternary.SereinCleanTests

/-! One row simultaneously serving every projection. -/
namespace Ternary.SereinClean
open Cycle Lift
set_option maxHeartbeats 11340000
set_option maxRecDepth 11346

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
theorem pick {F : Family n} (a : Valid F) (t : Frame U) (h : k+r=n) :
    ∃ v, Allowed U v ∧ gain r*rating F U≤room r*rating F (adv U v) := by
  apply SereinCounted.choose (columns (n+1)) _ _ _ _ (SereinBalance.positive t h)
  change gain r*rating F U*mass U ≤ _
  rw [exchange,Nat.mul_comm _ (mass U),rating,←sumI_mul,←sumI_mul,←sumI_mul]
  apply sumI_mono
  intro i
  rw [←total_scale,←total_scale,←total_scale]
  apply total_le
  intro x _
  rw [Nat.mul_comm (mass U)]
  exact SereinCounted.line (a i x).1 t h (a i x).2

end Ternary.SereinClean
