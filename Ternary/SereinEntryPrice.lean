import Ternary.SereinEntryFrame

/-! Weighted kernel counts for a linear family of row tests. -/
namespace Ternary.SereinEntry
open Cycle Lift
set_option maxHeartbeats 11270000
set_option maxRecDepth 11276

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
theorem weighted (t : Linear U) (w : V d → Nat)
    (s : ∀ b, b≠zeroG k → ∃ v, form v (U b)=true ∧ ∀ x, w (plus x v)=w x) :
    2^k*total (columns d) (fun v => w v*bit (Orth U v))=total (columns d) w := by
  apply SereinSlice.kernel (columns d) w (fun v b => form v (U b))
  · intro v; rw [t.1,SereinForm.flat]
  · intro v a b; rw [t.2,SereinForm.right]
  intro b e
  obtain ⟨v,p,q⟩ := s b e
  exact SereinAngle.toggle _ _ (fun x => plus x v) (fun x => form x (U b))
    (fun g => SereinForm.translate g v) q (fun x => by rw [SereinForm.left,p]; simp)

theorem size (t : Frame U) :
    2^k*total (columns d) (fun v => bit (Orth U v))=N d*N d := by
  have a : ∀ b, b≠zeroG k →
      ∃ v, form v (U b)=true ∧ ∀ _ : V d, (1 : Nat)=1 := by
    intro b e
    obtain ⟨v,h⟩ := SereinForm.detect (fun u => e (t.2.1 b u))
    exact ⟨v,h,fun _ => rfl⟩
  simpa only [Nat.one_mul,total_const,columns_size] using weighted t.1 (fun _ => 1) a

end Ternary.SereinEntry
