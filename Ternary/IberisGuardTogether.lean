import Ternary.IberisGuardPair

/-! A joint exceptional set over every displacement scale and both orientations. -/
namespace Ternary.IberisGuard
open Cycle Lift
set_option maxHeartbeats 18760000
set_option maxRecDepth 18766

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
open IberisSigns
theorem together (A : List (Box n)) (p : 0<h) (r : 0<R) (d : n≤R^2) :
    h*volume (fun x => ¬Guard h R A x)≤2*(A.length*2^n) := by
  apply Nat.le_trans _ (tail A p r d)
  apply Nat.mul_le_mul_left
  apply GentianCouple.monotone
  exact fun _ e => Classical.byContradiction (fun u => e (pair u))

end Ternary.IberisGuard
