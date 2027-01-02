import Ternary.IberisTrustAnchor

/-! Instantiate the graph-row budget with a possibly different orientation in each row. -/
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
theorem budget (p : ∀ B∈A, ∃ v, Signal v a l S B (A.filter (G B)))
    (r : 0<R) (e : ∀ B∈A, singles B≤R^2) (s : 0<S) :
    HyacinthCharter.Budget G A (2*a*S) (fun _ => l*(S+R)*2^n) := by
  intro B h H _
  obtain ⟨v,f⟩ := p B h
  exact anchor H f r (e B h) s

end Ternary.IberisTrust
