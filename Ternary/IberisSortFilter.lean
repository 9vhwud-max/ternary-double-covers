import Ternary.IberisSelectFloor

/-! Compare the next price layer at a fixed window. -/
namespace Ternary.IberisSort
open Cycle Lift
set_option maxHeartbeats 18650000
set_option maxRecDepth 18656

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
theorem window (H k : Nat) (f : Box n → Nat) (U : List (Box n)) (x : Window n) :
    let L := units (sweep f U k) x
    let V := units (sweep f U (k+1)) x
    (k+1)*debit H V.length+whole H L f ≤ (k+1)*debit H L.length+whole H V f ∧
    (k+1)*kept H V+advance H L f=(k+1)*kept H L+advance H V f := by
  unfold units
  rw [sublist,sublist]
  exact quota H k f _

end Ternary.IberisSort
