import Ternary.SereinDualImage

/-! Exact mass of admissible independent extensions. -/
namespace Ternary.SereinCount
open Cycle Lift
set_option maxHeartbeats 11300000
set_option maxRecDepth 11306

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
def Allowed (U : G k → V d) (v : V d) := Orth U v ∧ ¬Hit U v

noncomputable def mass (U : G k → V d) :=
  total (columns d) (fun v => bit (Allowed U v))

theorem remove (t : Frame U) :
    mass U+N k=total (columns d) (fun v => bit (Orth U v)) := by
  unfold mass
  rw [←SereinDual.span t,←total_plus]
  apply agree
  intro x
  by_cases h : Hit U x
  · have a : Orth U x := by
      obtain ⟨b,rfl⟩ := h
      exact t.2.2 b
    simp [Allowed,h,a,bit]
  simp [Allowed,h,bit]

theorem cost (t : Frame U) : N k*mass U+N k*N k=N d*N d := by
  rw [←Nat.mul_add,remove t]
  exact SereinEntry.size t

end Ternary.SereinCount
