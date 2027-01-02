import Ternary.IberisSortEnd

/-! The integrated whole-list saving can only decrease at a new level. -/
namespace Ternary.IberisBudget
open Cycle Lift
set_option maxHeartbeats 18660000
set_option maxRecDepth 18666

open Lower Chart
open HyacinthAtom (debit)
open GentianLedger (whole kept advance)
open GentianZone (within)
open GentianChannels (span)
open GentianVariance (singles)
open IberisOrder IberisWeave IberisFinal IberisPrefix IberisQuota IberisAmount
variable {n H R S l a k : Nat} {v : Bool} {B C : Box n} {U A : List (Box n)}
variable {f g : Box n → Nat}
open IberisAnchor
open IberisSelect
open IberisSort
theorem whole_step (H k : Nat) (f : Box n → Nat) (U : List (Box n)) (B : Box n) :
    (k+1)*entire H B (sweep f U (k+1))+tax H B (sweep f U k) f ≤
    (k+1)*entire H B (sweep f U k)+tax H B (sweep f U (k+1)) f := by
  have e := GentianWeights.mono B (fun x => (window H k f U x).1)
  simp only [GentianWeights.plus,GentianWeights.times] at e
  exact e

end Ternary.IberisBudget
