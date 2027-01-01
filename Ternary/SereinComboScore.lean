import Ternary.SereinDeltaThin

/-! From passing row tests to good lines in one actual table. -/
namespace Ternary.SereinCombo
open Cycle Lift
set_option maxHeartbeats 11440000
set_option maxRecDepth 11446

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
open SereinOrth (prod)
open SereinBalance (gain room)
theorem covered (T : Data n (n+1)) :
    rating (SereinChoice.linesAt n) (rows T)≤score T := by
  apply sumI_mono
  intro i
  apply total_le
  intro x _
  by_cases h : Good (SereinChoice.linesAt n i x) (rows T)
  · rw [yes h]
    have q := SereinDelta.apply_line T i x h
    simp [test,ok,q]
  rw [no h]
  exact Nat.zero_le _

theorem many (n : Nat) :
    ∃ T : Data n (n+1), Frame (rows T) ∧
      prod gain n*((n+1)*3^n)≤prod room n*score T := by
  obtain ⟨W,a,h,e⟩ := SereinChoice.frame n
  obtain ⟨T,rfl⟩ := SereinTable.realize a
  exact ⟨T,h,Nat.le_trans e (Nat.mul_le_mul_left _ (covered T))⟩

end Ternary.SereinCombo
