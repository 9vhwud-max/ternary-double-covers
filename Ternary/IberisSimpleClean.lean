import Ternary.IberisSimpleFinite

/-! Drop the finite improvement to isolate a single inverse tail. -/
namespace Ternary.IberisSimple
open Cycle Lift
set_option maxHeartbeats 18730000
set_option maxRecDepth 18736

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
theorem clean (A : List (Box n)) (v : Bool) (p : 0<h) (r : 0<R) (d : n≤R^2) :
    h*volume (Event (join v h R) A)≤A.length*2^n := by
  have z := (uniform (simple v p r n) (fun B _ => ⟨v,eligible A B v h R⟩) r d r).2
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*R)
  grind

end Ternary.IberisSimple
