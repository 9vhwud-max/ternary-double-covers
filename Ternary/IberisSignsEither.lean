import Ternary.IberisRegularBackward

/-! A single union event for both directions of the relative-price test. -/
namespace Ternary.IberisSigns
open Cycle Lift
set_option maxHeartbeats 18750000
set_option maxRecDepth 18756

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
open IberisRegular
def Check (h R : Nat) (A : List (Box n)) (x : Window n) :=
  Event (join true h R) A x ∨ Event (join false h R) A x

theorem either (h R : Nat) (A : List (Box n)) :
    volume (Check h R A)≤
      volume (Event (join true h R) A)+volume (Event (join false h R) A) :=
  GentianVolume.vol_add fun _ p => p

end Ternary.IberisSigns
