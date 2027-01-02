import Ternary.KolkwitziaSubsetFilter

/-! Removing positions cannot increase any nonnegative forward sum. -/
namespace Ternary.KolkwitziaSubset
open Cycle Lift
set_option maxHeartbeats 19410000
set_option maxRecDepth 19416

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer
open KolkwitziaBridge

theorem filter_forward (x : List α) (b : α → Bool) (f : α → α → Nat) :
    forward f (x.filter b) ≤ forward f x := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    rw [List.filter_cons,forward]
    split
    · rw [forward]
      exact Nat.add_le_add (filter_total x b (f a)) ih
    · omega

end Ternary.KolkwitziaSubset
