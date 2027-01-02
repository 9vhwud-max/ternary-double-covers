import Ternary.KolkwitziaPaidFirst

/-! A passive payoff commutes with the forward-pair averaging identity. -/
namespace Ternary.KolkwitziaPaid
open Cycle Lift
set_option maxHeartbeats 19480000
set_option maxRecDepth 19486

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

theorem pair_count (X : List α) (k q : Nat) (g : List (List α) → Nat) :
    X.length^2*total (sample q X) (collect X k g) =
    FreesiaScale.cost q*X.length^q*payout X (k+1) g := by
  unfold KolkwitziaTail.collect
  rw [transpose,first_pair,←total_scale,←total_scale]
  exact equal_on _ (fun A _ => two_draws X q (fun i j => g ([i,j]::A)))

end Ternary.KolkwitziaPaid
