import Ternary.SereinDeltaBalanced

/-! Thin fibres for each projected basis. -/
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
theorem thin (T : Data n n) (x : Point n)
    (h : ∀ b, projected T x b=zeroG n → b=zeroG n) :
    Thin (counts T x) := by
  intro a
  have e := constant (counts T x)
    (fun b u => SereinSmall.period T x b (fun j => u (h b j))) a
  rw [(properties T x).2.1] at e
  apply Nat.le_of_mul_le_mul_left _ (SereinBalance.pos n)
  rw [e,Nat.mul_one]
  exact Nat.le_refl _

theorem apply_line (T : Data n (n+1)) (i : Fin (n+1)) (x : Point n)
    (h : Good (SereinChoice.linesAt n i x) (rows T)) : Thin (counts (shrink T i) x) := by
  apply thin
  intro b e
  exact h b ((SereinDrop.at_line i x T b).trans e)

end Ternary.SereinDelta
