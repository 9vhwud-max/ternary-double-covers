import Ternary.IberisBudgetWhole

/-! At the same level the retained-list saving is preserved. -/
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
theorem retained_step (H k : Nat) (f : Box n → Nat) (U : List (Box n)) (B : Box n) :
    (k+1)*retain H B (sweep f U (k+1))+due H B (sweep f U k) f =
    (k+1)*retain H B (sweep f U k)+due H B (sweep f U (k+1)) f := by
  have e := congrArg (within B) (funext fun x => (window H k f U x).2)
  simp only [GentianWeights.plus,GentianWeights.times] at e
  exact e

end Ternary.IberisBudget
