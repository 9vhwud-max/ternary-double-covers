import Ternary.LantanaBudgetWide

/-! Apply the unit bound to a prescribed number of binary rows. -/
namespace Ternary.LantanaBudget
open Cycle Lift
set_option maxHeartbeats 19710000
set_option maxRecDepth 19716

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives

theorem heads {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (w : Rows 2 A) (l : A.length=k)
    (v : Coloured C f) (hx : Fixed x P R f) :
    total x (fun a => test (Aligned R (restrictLabel f a) A)) ≤
    C.length^(2*k) + forward (price P f A) x := by
  have e := unit_cap A v hx
  rw [entries w l] at e
  exact e

end Ternary.LantanaBudget
