import Ternary.KolkwitziaRecordRestrict

/-! Sum first over restricted last values, then over leading positions. -/
namespace Ternary.KolkwitziaRecord
open Cycle Lift
set_option maxHeartbeats 19380000
set_option maxRecDepth 19386

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry

theorem over_sum (X : List α) (V : α → Prop) (x : List γ) (g : γ → α → α → Nat) :
    total x (fun i => over X V (g i))=over X V (fun z w => total x (fun i => g i z w)) := by
  induction x with
  | nil =>
    have u := over_const X V 0
    simpa only [total_nil,Nat.zero_mul] using u.symm
  | cons a x ih => simp only [total_cons,ih,over_plus]

theorem over_drop (X : List α) (V : α → Prop) (f : α → α → Nat) :
    over X V f ≤ total X (fun z => total X (f z)) := by
  apply total_le
  intro z _
  apply Nat.le_trans (Nat.mul_le_mul_right _ (bit (V z)))
  rw [Nat.one_mul]
  apply total_le
  intro w _
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (f z w) (bit (V w))

end Ternary.KolkwitziaRecord
