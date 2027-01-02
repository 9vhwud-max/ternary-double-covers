import Ternary.IberisSignsEither

/-! Both signs cost at most two reciprocal tails. -/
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
theorem tail (A : List (Box n)) (p : 0<h) (r : 0<R) (d : n≤R^2) :
    h*volume (Check h R A)≤2*(A.length*2^n) := by
  have u := Nat.mul_le_mul_left h (either h R A)
  rw [Nat.mul_add] at u
  have i := clean A true p r d
  have j := clean A false p r d
  omega

end Ternary.IberisSigns
