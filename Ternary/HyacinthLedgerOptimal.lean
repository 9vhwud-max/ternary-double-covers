import Ternary.HyacinthLedgerSaturated

/-! A finite degree profile attains the reciprocal bound exactly. -/
namespace Ternary.HyacinthLedger
open Cycle Lift
set_option maxHeartbeats 18340000
set_option maxRecDepth 18346

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
open HyacinthProfile
open HyacinthIntegral
open HyacinthAverage
theorem optimal (p : Scale q m) :
    Additive (stack q m) ∧ (∀ i, i≤m → stack q m (debit i)=i*q) ∧
      (m+1)*stack q m (credit q m)=m*q*q := by
  have s : ∀ i, i≤m → stack q m (debit i)=i*q := fun _ h => sharp p h
  exact ⟨stacking q m,s,saturated (stacking q m) p s (Nat.le_refl m)⟩

end Ternary.HyacinthLedger
