import Ternary.SereinTrapFraction

/-! Many actual triangles in every class. -/
namespace Ternary.SereinLink
open Cycle Lift
set_option maxHeartbeats 11470000
set_option maxRecDepth 11476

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
theorem triangles (n : Nat) :
    ∃ T : Data n (n+1), Frame (rows T) ∧
      ∀ b, EvenAP (book T b) ∧
        3145668*((n+1)*3^n)≤10000000*lines (book T b) := by
  obtain ⟨T,p,q⟩ := SereinCombo.every n
  exact ⟨T,p,fun b => ⟨(q b).1,SereinTrap.fraction (q b).2⟩⟩

theorem nonempty (A : List (Box (n+1))) (a : EvenAP A)
    (h : 3145668*((n+1)*3^n)≤10000000*lines A) : 0<marks A := by
  have e : 0<3145668*((n+1)*3^n) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  rw [ap_marks A a.1]
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  cases A with
  | nil => rw [lines_nil,Nat.mul_zero] at h; omega
  | cons => exact Nat.succ_pos _

end Ternary.SereinLink
