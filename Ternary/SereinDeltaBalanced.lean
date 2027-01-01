import Ternary.SereinSmallPeriod

/-! A count function with enough periods is constant. -/
namespace Ternary.SereinDelta
open Cycle Lift
set_option maxHeartbeats 11430000
set_option maxRecDepth 11436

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
theorem extract (w : G k → Nat) (a : G k) :
    total (group k) (fun y => w y*bit (y=a))=w a := by
  have u (y : G k) : w y*bit (y=a)=w a*bit (y=a) := by
    by_cases h : y=a
    · rw [h]
    simp [no h]
  simp only [u,total_scale,SereinSlice.delta,Nat.mul_one]

theorem constant (w : G k → Nat)
    (h : ∀ b, b≠zeroG k → ∃ z, dot b z=true ∧ SereinSmall.Period w z)
    (a : G k) : N k*w a=total (group k) w := by
  let f := fun (y b : G k) => dot b (op y a)
  have t (b : G k) (e : b≠zeroG k) :
      2*total (group k) (fun y => w y*bit (f y b=false))=total (group k) w := by
    obtain ⟨z,r,p⟩ := h b e
    apply SereinAngle.toggle _ _ (fun y => op y z) _ (fun g => shift_sum g z) p
    intro y
    unfold f
    rw [Lapwing.right_comm y z a,SereinWord.add,r]
    simp
  have q := SereinSlice.kernel (group k) w f (fun _ => SereinWord.leftZero _)
    (fun _ _ _ => SereinWord.addLeft _ _ _) t
  have u (y : G k) : SereinSlice.Vanish (f y) ↔ y=a :=
    (SereinSpread.null (op y a)).trans SereinWord.cancel
  simp only [u,extract] at q
  exact q

end Ternary.SereinDelta
