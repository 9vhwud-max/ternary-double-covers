import Ternary.KolkwitziaRecordWhole

/-! A common sampler for all label maps in two free rows. -/
namespace Ternary.KolkwitziaLayer
open Cycle Lift
set_option maxHeartbeats 19390000
set_option maxRecDepth 19396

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

noncomputable def hitPair (R : List α → Prop) (y : List α) (f : InkAt α β)
    (z w : α) := forward (FreesiaMatched.price R f [[z,w]]) y

theorem single (X : List α) (R : List α → Prop) (y : List α) {f : InkAt α β}
    {C : List β} (v : Coloured C f) (many : C.length^2<y.length) :
    amount X 1 (common R y)^2 ≤ toll C.length y.length *
      over X (accepts R y) (hitPair R y f) := by
  rw [amount_one]
  refine Nat.le_trans (same_table X (accepts R y) y v) (Nat.mul_le_mul_left _ ?_)
  apply over_mono
  intro z hz w hw
  by_cases h : traceWord f y z=traceWord f y w
  · rw [yes h]
    exact middle v many hz hw h
  rw [no h]
  exact Nat.zero_le _

end Ternary.KolkwitziaLayer
