import Ternary.FreesiaCountFactor

/-! Sum out the chosen pair with its exact multiplicity. -/
namespace Ternary.FreesiaCount
open Cycle Lift
set_option maxHeartbeats 17260000
set_option maxRecDepth 17266

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
open FreesiaRecord
open FreesiaTwins
open FreesiaAttach
open FreesiaMatched
theorem charges_sum (X : List α) (k q : Nat) (P : List α → Prop)
    (f : InkAt α β) :
    X.length^2*total (sample q X) (charges X k P f) =
    FreesiaScale.cost q*X.length^q*cubes X (k+1) P f := by
  unfold charges
  rw [transpose,first_row,←total_scale,←total_scale]
  exact equal_on _ (fun A _ => two_draws X q (price P f A))

end Ternary.FreesiaCount
