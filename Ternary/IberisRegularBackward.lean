import Ternary.IberisRegularForward

/-! Read the high-displacement event on the other anchor. -/
namespace Ternary.IberisRegular
open Cycle Lift
set_option maxHeartbeats 18740000
set_option maxRecDepth 18746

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
open IberisWhole
variable {h : Nat} {x : Window n}
open IberisJoint
open IberisSimple
open FuchsiaSpread
theorem backward (p : pairs B≤pairs C) :
    join false h R B C=true ↔ h*(2*contrary B C+R)≤loss B C := by
  rw [criterion]
  simp only [Bool.not_false,GentianChannels.eq_true,GentianChannels.eq_false,←(reverse B C).2]
  have := orient p
  omega

end Ternary.IberisRegular
