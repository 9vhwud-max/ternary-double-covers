import Ternary.IberisWholeGraph

/-! A dimension-only version with no assumption on the list. -/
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
theorem uniform (i : Simple G)
    (p : ∀ B∈A, ∃ v, Signal v a l S B (A.filter (G B)))
    (r : 0<R) (d : n≤R^2) (s : 0<S) :
    2*a*S*(A.length+1)*volume (Event G A)≤A.length*(l*(S+R)*(A.length*2^n)) ∧
    2*a*S*volume (Event G A)≤l*(S+R)*(A.length*2^n) := by
  apply graph i p r _ s
  intro B _
  have := GentianVariance.all_sides B
  omega

end Ternary.IberisWhole
