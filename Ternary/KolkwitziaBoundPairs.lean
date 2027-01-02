import Ternary.KolkwitziaSumCap

/-! Charge a two-row tail to the leading pairs that complete it. -/
namespace Ternary.KolkwitziaBound
open Cycle Lift
set_option maxHeartbeats 19440000
set_option maxRecDepth 19446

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
open KolkwitziaSubset
open KolkwitziaSelect
open KolkwitziaSum

noncomputable def leading (P : List α → Prop) (f : InkAt α β) (x : List α)
    (A : List (List α)) := forward (price P f A) x

noncomputable def receipt (P : List α → Prop) (f : InkAt α β) (x y : List α)
    (z w : α) := forward (fun i j => leading P f x [[i,j],[z,w]]) y

theorem four {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    (v : Coloured C f) (hx : Fixed x P R f) (i j z w : α) :
    total x (fun a => price R (restrictLabel f a) [[z,w]] i j) ≤
    C.length^4 + x.length*leading P f x [[i,j],[z,w]] :=
  KolkwitziaSum.cap [[i,j],[z,w]] v hx

end Ternary.KolkwitziaBound
