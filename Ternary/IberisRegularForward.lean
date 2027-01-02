import Ternary.IberisSimpleClean

/-! Read the high-disagreement event on the lower-rank anchor. -/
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
theorem forward (p : pairs B≤pairs C) :
    join true h R B C=true ↔ h*(2*loss C B+R)≤contrary B C := by
  rw [criterion]
  simp only [Bool.not_true,GentianChannels.eq_true,GentianChannels.eq_false,←(reverse B C).2]
  have z := Nat.mul_le_mul_left h (show 2*loss B C+R≤2*loss C B+R from by
    have := orient p; omega)
  omega

end Ternary.IberisRegular
