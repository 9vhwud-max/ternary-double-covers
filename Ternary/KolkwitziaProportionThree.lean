import Ternary.KolkwitziaUniformPrefix

/-! A three-row power estimate with freely chosen sample widths. -/
namespace Ternary.KolkwitziaProportion
open Cycle Lift
set_option maxHeartbeats 19520000
set_option maxRecDepth 19526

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
open KolkwitziaUniform

def expense (c q t : Nat) := FreesiaScale.cost q*headCost c q t

theorem three (X : List α) (P : List α → Prop) {C : List β} {f : InkAt α β}
    (hX : 0<X.length) (v : Coloured C f) (many : C.length^2<t)
    (wide : FreesiaScale.cost t*C.length^4<q) :
    X.length^6*amount X 3 P^(q*(t*2)) ≤
    (X.length^3)^(q*(t*2))*(expense C.length q t*cubes X 3 P f) :=
  lift_row hX (Nat.lt_of_le_of_lt (Nat.zero_le _) wide)
    (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) many) (by decide : 0<2))
    (head_bound X P hX v many wide)

end Ternary.KolkwitziaProportion
