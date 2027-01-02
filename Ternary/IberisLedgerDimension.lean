import Ternary.IberisCarryThrough

/-! The last relevant price is no larger than the dimension. -/
namespace Ternary.IberisLedger
open Cycle Lift
set_option maxHeartbeats 18690000
set_option maxRecDepth 18696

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
open IberisBudget
open IberisInterest
open IberisCarry
theorem dimension (v : Bool) (B C : Box n) : span v B C≤n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [GentianHead.span_step,GentianMeeting.firstLoss]
    have b := GentianChannels.atMost v B.1 C.1
    have c := ih B.2 C.2
    omega

end Ternary.IberisLedger
