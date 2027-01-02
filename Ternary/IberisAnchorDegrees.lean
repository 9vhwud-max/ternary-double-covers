import Ternary.IberisAccountSweep

/-! Whole degrees and retained degrees on one mark cube. -/
namespace Ternary.IberisAnchor
open Cycle Lift
set_option maxHeartbeats 18630000
set_option maxRecDepth 18636

open Lower Chart
open HyacinthAtom (debit)
open GentianLedger (whole kept advance)
open GentianZone (within)
open GentianChannels (span)
open GentianVariance (singles)
open IberisOrder IberisWeave IberisFinal IberisPrefix IberisQuota IberisAmount
variable {n H R S l a k : Nat} {v : Bool} {B C : Box n} {U A : List (Box n)}
variable {f g : Box n → Nat}
def entire (H : Nat) (B : Box n) (U : List (Box n)) :=
  within B (fun x => debit H (units U x).length)

def retain (H : Nat) (B : Box n) (U : List (Box n)) :=
  within B (fun x => kept H (units U x))

theorem entire_le (H : Nat) (B : Box n) (U : List (Box n)) :
    entire H B U≤retain H B U := by
  apply GentianWeights.mono
  intro x
  rw [GentianLedger.kept_eq,debit]
  split <;> omega

end Ternary.IberisAnchor
