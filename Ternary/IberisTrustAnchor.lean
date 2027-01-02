import Ternary.IberisLedgerReturn

/-! Normalize the reverse loss without a common upper cutoff. -/
namespace Ternary.IberisTrust
open Cycle Lift
set_option maxHeartbeats 18700000
set_option maxRecDepth 18706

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
open IberisLedger
variable {G : Box n → Box n → Bool}
theorem anchor (H : Nat) (p : Signal v a l S B U)
    (r : 0<R) (e : singles B≤R^2) (s : 0<S) :
    2*a*S*entire H B U≤H*(l*(S+R)*2^n) := by
  have u := original H p r e s
  have w := Nat.mul_le_mul_left (l*S) (ceiling H B U)
  grind

end Ternary.IberisTrust
