import Ternary.IberisLedgerDimension

/-! Restore the original row, keeping the actual retained degree. -/
namespace Ternary.IberisLedger
open Cycle Lift
set_option maxHeartbeats 18690000
set_option maxRecDepth 18696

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
theorem original (H : Nat) (p : Signal v a l S B U)
    (r : 0<R) (e : singles B≤R^2) (s : 0<S) :
    2*a*S*entire H B U≤l*S*retain H B U+l*R*(H*2^n) := by
  have z := through H n p r e s
  have w := end_count H B (U:=U) (fun C _ => dimension (!v) B C)
  rw [w.1,w.2] at z
  exact z

end Ternary.IberisLedger
