import Ternary.KolkwitziaLayerSingle

/-! The same qualifying pairs work before selecting a head. -/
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

def restrictLabel (f : InkAt α β) (a : α) : InkAt α β := fun t i => f (a::t) i

theorem all_heads (X : List α) (R : List α → Prop) (x y : List α) {f : InkAt α β}
    {C : List β} (v : Coloured C f) (many : C.length^2<y.length) :
    x.length*amount X 1 (common R y)^2 ≤ toll C.length y.length *
      over X (accepts R y) (fun z w =>
        total x (fun a => hitPair R y (restrictLabel f a) z w)) := by
  have u := total_le x (fun _ => amount X 1 (common R y)^2)
    (fun a => toll C.length y.length * over X (accepts R y) (hitPair R y (restrictLabel f a)))
    (fun a _ => single X R y (f:=restrictLabel f a) (fun _ _ => v _ _) many)
  rw [total_const,total_scale,over_sum] at u
  rw [Nat.mul_comm x.length]
  exact u

end Ternary.KolkwitziaLayer
