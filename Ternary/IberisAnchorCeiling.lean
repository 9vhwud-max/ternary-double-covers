import Ternary.IberisAnchorDegrees

/-! The retained degree is capped before summation. -/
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
theorem ceiling (H : Nat) (B : Box n) (U : List (Box n)) :
    retain H B U≤H*2^n := by
  rw [←GentianWeights.weight B H]
  exact GentianWeights.mono B (fun _ => GentianLedger.room_left _ _)

end Ternary.IberisAnchor
