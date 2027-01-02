import Ternary.KolkwitziaEntryPay

/-! Work only over pairs of qualifying last values. -/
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

theorem over_mono (X : List α) (V : α → Prop) {f g : α → α → Nat}
    (e : ∀ z, V z → ∀ w, V w → f z w≤g z w) : over X V f ≤ over X V g := by
  apply total_le
  intro z _
  by_cases hz : V z
  · apply Nat.mul_le_mul_left
    apply total_le
    intro w _
    by_cases hw : V w
    · exact Nat.mul_le_mul_left _ (e z hz w hw)
    simp only [no hw,Nat.zero_mul,Nat.le_refl]
  simp only [no hz,Nat.zero_mul,Nat.le_refl]

theorem over_plus (X : List α) (V : α → Prop) (f g : α → α → Nat) :
    over X V (fun z w => f z w+g z w)=over X V f+over X V g := by
  simp only [over,Nat.mul_add,total_plus]

end Ternary.KolkwitziaRecord
