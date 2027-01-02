import Ternary.IberisInterestDrift

/-! The sorted zero layer has no reverse payment. -/
namespace Ternary.IberisCarry
open Cycle Lift
set_option maxHeartbeats 18680000
set_option maxRecDepth 18686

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
theorem initial (H : Nat) (B : Box n) (U : List (Box n)) (f : Box n → Nat) :
    due H B (sweep f U 0) f=0 :=
  due_zero H B (fun _ u => Nat.eq_zero_of_le_zero (swept.mp u).2)

end Ternary.IberisCarry
