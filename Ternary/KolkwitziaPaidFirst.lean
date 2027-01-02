import Ternary.KolkwitziaTailRow

/-! Sample one binary row under an arbitrary nonnegative payoff. -/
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

noncomputable def payout (X : List α) (k : Nat) (g : List (List α) → Nat) :=
  total (sample k (sample 2 X)) g

theorem first_pair (X : List α) (k : Nat) (g : List (List α) → Nat) :
    payout X (k+1) g =
    total (sample k (sample 2 X)) (fun A =>
      total X (fun i => total X (fun j => g ([i,j]::A)))) := by
  rw [payout,sample_sum,transpose]
  exact equal_on _ (fun A _ => double_draw X (fun z => g (z::A)))

end Ternary.KolkwitziaPaid
