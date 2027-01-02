import Ternary.IberisSelectCost

/-! A reverse-price term survives the degree cutoff exactly. -/
namespace Ternary.IberisSelect
open Cycle Lift
set_option maxHeartbeats 18640000
set_option maxRecDepth 18646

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
theorem floor (H : Nat) (B : Box n) (p : Priced f g a l S U) :
    a*(2*tax H B U f+S*entire H B U)≤l*tax H B U g := by
  have i (x : Window n) : Priced f g a l S (units U x) :=
    fun C h => p C (List.mem_filter.mp h).1
  have e := GentianWeights.mono B (fun x => curve H (i x))
  simp only [GentianWeights.times,GentianWeights.plus] at e
  exact e

end Ternary.IberisSelect
