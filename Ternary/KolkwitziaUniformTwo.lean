import Ternary.KolkwitziaCashLast

/-! Average the two-row tail while the leading word remains fixed. -/
namespace Ternary.KolkwitziaUniform
open Cycle Lift
set_option maxHeartbeats 19510000
set_option maxRecDepth 19516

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
open KolkwitziaBound
open KolkwitziaCharge
open KolkwitziaPair
open KolkwitziaTail
open KolkwitziaPaid
open KolkwitziaDual
open KolkwitziaCash

def middleCost (c q t : Nat) := FreesiaScale.cost t*lastCost c q t

theorem tail_two {X : List α} {C : List β} {f : InkAt α β} {x : List α}
    {P R : List α → Prop} (hX : 0<X.length) (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^2<t) (wide : FreesiaScale.cost t*C.length^4<x.length) :
    X.length^4*amount X 2 R^(t*2) ≤
    (X.length^2)^(t*2)*(middleCost C.length x.length t*charges X 2 P f x) :=
  lift_row hX (Nat.lt_of_le_of_lt (Nat.zero_le _) many) (by decide : 0<2)
    (last_bound X v hx many wide)

end Ternary.KolkwitziaUniform
