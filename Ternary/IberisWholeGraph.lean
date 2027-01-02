import Ternary.IberisTrustBudget

/-! Variable reverse prices on a symmetric graph with arbitrary marked multiplicities. -/
namespace Ternary.IberisWhole
open Cycle Lift
set_option maxHeartbeats 18710000
set_option maxRecDepth 18716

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
open IberisTrust
open HyacinthRow (Simple)
open HyacinthIncident (Event)
open GentianVolume (volume)
theorem graph (i : Simple G)
    (p : ∀ B∈A, ∃ v, Signal v a l S B (A.filter (G B)))
    (r : 0<R) (e : ∀ B∈A, singles B≤R^2) (s : 0<S) :
    2*a*S*(A.length+1)*volume (Event G A)≤A.length*(l*(S+R)*(A.length*2^n)) ∧
    2*a*S*volume (Event G A)≤l*(S+R)*(A.length*2^n) := by
  have z := HyacinthPrice.spend i (budget p r e s)
  rw [HyacinthSieve.constant,show A.length*(l*(S+R)*2^n)=l*(S+R)*(A.length*2^n) by grind] at z
  exact z

end Ternary.IberisWhole
