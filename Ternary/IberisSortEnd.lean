import Ternary.IberisSortFilter

/-! Recover the unsorted degree charge after the last price. -/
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
theorem end_count (H : Nat) (B : Box n) (e : ∀ C∈U, f C≤k) :
    entire H B (sweep f U k)=entire H B U ∧
    retain H B (sweep f U k)=retain H B U := by
  have u (x : Window n) : (units (sweep f U k) x).length=(units U x).length := by
    unfold units
    rw [sublist]
    exact complete (fun C h => e C (List.mem_filter.mp h).1)
  simp only [entire,retain,GentianLedger.kept_eq,u,and_self]

end Ternary.IberisSort
