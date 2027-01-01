import Ternary.SereinCountedLine

/-! Joint score across all directions and all ternary base words. -/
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
abbrev Family (n : Nat) := Fin (n+1) → Point n → V (n+1) → G n
def Valid (F : Family n) := ∀ i x, Probe (F i x) ∧ lost (F i x)=4*N n
noncomputable def rating (F : Family n) (U : G k → V (n+1)) :=
  sumI (fun i => total (grid n) (fun x => bit (Good (F i x) U)))

theorem exchange (F : Family n) (U : G k → V (n+1)) :
    total (columns (n+1)) (fun v => bit (Allowed U v)*rating F (adv U v)) =
    sumI (fun i => total (grid n) (fun x => total (columns (n+1))
      (fun v => bit (Allowed U v)*bit (Good (F i x) (adv U v))))) := by
  unfold rating
  simp only [←sumI_mul,←total_scale]
  simp only [flip_sum (grid n) (columns (n+1))]
  rw [sumI_swap]

end Ternary.SereinClean
