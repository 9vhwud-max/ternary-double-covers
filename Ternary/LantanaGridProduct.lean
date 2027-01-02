import Ternary.LantanaGridScore

/-! On the product index list this is a sum over old indices and all heads. -/
namespace Ternary.LantanaGrid
open Cycle Lift
set_option maxHeartbeats 19740000
set_option maxRecDepth 19746

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord

theorem score_product (R : List α → Prop) (I : List γ)
    (f : γ → InkAt α β) (x : List α) (A : List (List α)) :
    score R (product I x) (descend f) A =
    total I (fun i => total x (fun a => test (Aligned R (restrictLabel (f i) a) A))) :=
  product_sum I x (fun p => test (Aligned R (descend f p) A))

end Ternary.LantanaGrid
