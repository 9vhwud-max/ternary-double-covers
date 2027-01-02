import Ternary.IberisWholeUniform

/-! Compare a forward price with twice the observed reverse price plus a floor. -/
namespace Ternary.IberisJoint
open Cycle Lift
set_option maxHeartbeats 18720000
set_option maxRecDepth 18726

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
def rule (v : Bool) (h R : Nat) (B C : Box n) :=
  decide (h*(2*span (!v) B C+R)≤span v B C)

def join (v : Bool) (h R : Nat) (B C : Box n) :=
  rule v h R B C && rule v h R C B

theorem criterion :
    join v h R B C=true ↔
    h*(2*span (!v) B C+R)≤span v B C ∧ h*(2*span (!v) C B+R)≤span v C B := by
  simp [join,rule]

end Ternary.IberisJoint
