import Ternary.SereinAverageAdjoin

/-! Preservation of every good test with no new collision. -/
namespace Ternary.SereinAverage
open Cycle Lift
set_option maxHeartbeats 11310000
set_option maxRecDepth 11316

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
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
theorem iso (t : Iso U) (z : Orth U v) : Iso (adv U v) := by
  rintro ⟨a,b⟩ ⟨c,e⟩
  have r (x : G k) : form (U x) v=false := by rw [SereinForm.flip]; exact z x
  have s (x : G k) : form v (U x)=false := z x
  unfold Iso at t
  cases a <;> cases c <;>
    simp [adv,SereinForm.right,SereinForm.left,t,r,s,SereinForm.alt]

theorem frame (t : Frame U) (a : Allowed U v) : Frame (adv U v) :=
  ⟨linear t.1,free t.2.1 a,iso t.2.2 a.1⟩

theorem survive (q : Probe P) (g : Good P U) (a : Keep P U v) :
    Good P (adv U v) := by
  rintro ⟨b,c⟩ e
  cases b
  · exact congrArg (fun z => (false,z)) (g c e)
  change P (plus v (U c))=zeroG n at e
  rw [q.add,SereinWord.cancel] at e
  exact False.elim (a.2 ⟨c,e⟩)

end Ternary.SereinAverage
