import Ternary.SereinTailCollisions

/-! Point masses on the row space. -/
namespace Ternary.SereinDual
open Cycle Lift
set_option maxHeartbeats 11290000
set_option maxRecDepth 11296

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
theorem meet (A B : Prop) : bit (A ∧ B)=bit A*bit B := by
  by_cases a : A <;> simp [bit,a]

theorem delta (z : V d) : total (columns d) (fun x => bit (x=z))=1 := by
  obtain ⟨a,b⟩ := z
  rw [columns,cross_sum]
  simp only [Prod.mk.injEq,meet,total_scale,SereinSlice.delta,Nat.mul_one]

def Hit (H : G k → α) (v : α) : Prop := ∃ b, v=H b

theorem image (H : G k → α) (h : ∀ a b, H a=H b → a=b) (v : α) :
    total (group k) (fun b => bit (v=H b))=bit (Hit H v) := by
  by_cases z : Hit H v
  · rw [yes z]
    obtain ⟨b,rfl⟩ := z
    rw [←SereinSlice.delta b]
    apply agree
    intro a
    rw [show H b=H a ↔ a=b from ⟨fun e => h _ _ e.symm,fun e => congrArg H e.symm⟩]
  have m (b : G k) : ¬v=H b := fun e => z ⟨b,e⟩
  simp only [no z,no (m _),total_const,Nat.zero_mul]

end Ternary.SereinDual
