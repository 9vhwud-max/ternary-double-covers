import Ternary.SereinPairPartner

/-! A balanced test on any surjective projection. -/
namespace Ternary.SereinSpread
open Cycle Lift
set_option maxHeartbeats 11370000
set_option maxRecDepth 11376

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
theorem null (z : G n) :
    SereinSlice.Vanish (fun b => dot b z) ↔ z=zeroG n := by
  constructor
  · intro h
    by_cases a : z=zeroG n
    · exact a
    obtain ⟨b,t⟩ := SereinWord.detector a
    rw [SereinWord.comm] at t
    have w : dot b z=false := h b
    rw [t] at w
    contradiction
  intro h b
  subst z
  exact SereinWord.rightZero _

theorem divide (q : Probe P) (a : ∀ b, ∃ v, P v=b) (b : G n) (e : b≠zeroG n) :
    2*total (columns d) (fun v => 1*bit (dot b (P v)=false))=
    total (columns d) (fun _ => 1) := by
  obtain ⟨c,h⟩ := SereinWord.detector e
  obtain ⟨v,rfl⟩ := a c
  apply SereinAngle.toggle _ _ (fun y => plus y v) _ (fun g => SereinForm.translate g v)
    (fun _ => rfl)
  intro x
  rw [q.add,SereinWord.add,h]
  simp

end Ternary.SereinSpread
