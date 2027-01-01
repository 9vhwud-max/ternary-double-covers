import Ternary.SereinComboScore

/-! The simultaneous line guarantee in every label class. -/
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
theorem every (n : Nat) :
    ∃ T : Data n (n+1), Frame (rows T) ∧
      ∀ b, EvenAP (book T b) ∧
        prod gain n*((n+1)*3^n)≤prod room n*lines (book T b) := by
  obtain ⟨T,h,e⟩ := many n
  exact ⟨T,h,fun b => ⟨⟨all_pair _ _,even_hits _ _⟩,
    Nat.le_trans e (Nat.mul_le_mul_left _ (paid T b))⟩⟩

theorem light (n : Nat) :
    ∃ A : List (Box (n+1)), EvenAP A ∧ marks A≤2*3^(n+1) ∧
      prod gain n*((n+1)*3^n)≤prod room n*lines A := by
  obtain ⟨T,_,p⟩ := every n
  obtain ⟨b,q⟩ := small_book T
  refine ⟨book T b,(p b).1,?_,(p b).2⟩
  rw [ap_marks _ (p b).1.1,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ q

end Ternary.SereinCombo
