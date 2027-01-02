import Ternary.IberisBudgetRetained

/-! A relative charge along the singleton support of one box. -/
namespace Ternary.IberisInterest
open Cycle Lift
set_option maxHeartbeats 18670000
set_option maxRecDepth 18676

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
def Signal (v : Bool) (a l S : Nat) (B : Box n) (U : List (Box n)) :=
  Priced (span (!v) B) (span v B) a l S U

theorem restrict (p : Signal v a l S B U) (k : Nat) :
    Signal v a l S B (sweep (span (!v) B) U k) :=
  fun C u => p C (swept.mp u).1

end Ternary.IberisInterest
