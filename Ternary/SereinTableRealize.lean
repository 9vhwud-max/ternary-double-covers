import Ternary.SereinTableLabel

/-! Every recursively constructed frame comes from a genuine table. -/
namespace Ternary.SereinTable
open Cycle Lift
set_option maxHeartbeats 11400000
set_option maxRecDepth 11406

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
theorem push_rows (T : Data k d) (v : V d) :
    rows (push T v)=SereinAverage.adv (rows T) v := by
  funext b
  induction d with
  | zero => cases p : b.1 <;> simp only [rows,SereinAverage.adv,p] <;> rfl
  | succ d ih =>
    have j (x y : Bool) (u : V d) :
        plus v (SereinPair.join x y u)=SereinPair.join (v.1.1 ^^ x) (v.2.1 ^^ y)
          (plus (SereinPair.tail v) u) := rfl
    have w := ih T.2 (SereinPair.tail v)
    cases p : b.1 <;> simp [rows,push,dot,SereinAverage.adv,p,j] at w ⊢ <;> rw [w]

theorem realize (t : SereinOrth.Rows d U) : ∃ T : Data k d, rows T=U := by
  induction t with
  | start => exact ⟨nil _,zero _⟩
  | more v _ ih =>
    obtain ⟨T,rfl⟩ := ih
    exact ⟨push T v,push_rows _ _⟩

end Ternary.SereinTable
