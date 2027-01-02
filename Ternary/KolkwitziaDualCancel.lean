import Ternary.KolkwitziaDualAverage

/-! The sampling mass cancels even for an arbitrary payoff function. -/
namespace Ternary.KolkwitziaDual
open Cycle Lift
set_option maxHeartbeats 19490000
set_option maxRecDepth 19496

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

theorem cancel {X : List α} {P : List α → Prop} {F : Nat} {g : List (List α) → Nat}
    (hX : 0<X.length) (hn : 0<n) (h : Point X P k q n F g) :
    X.length^(2*k)*X.length^2*(total (sample q X) (fun x => amount X k (common P x)))^n ≤
    (X.length^q*X.length^k)^n * (FreesiaScale.cost q*F*payout X (k+1) g) :=
  FreesiaQuotient.remove_row (Nat.pow_pos hX) (average hn h) (pair_count X k q g) rfl

end Ternary.KolkwitziaDual
