import Ternary.HyacinthProfileExchange

/-! Integrate the capped first moment by an exact discrete potential. -/
namespace Ternary.HyacinthIntegral
open Cycle Lift
set_option maxHeartbeats 18320000
set_option maxRecDepth 18326

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
open HyacinthProfile
theorem every (t : Additive T) (p : Scale q m)
    (c : ∀ i, i≤m → Y*T (debit i)≤i*Z) (h : H≤m) :
    Potential q Y Z H (T (debit H)) (T (credit q H)) ∧
    Y*(H+1)*T (credit q H)≤H*q*Z := by
  induction H with
  | zero =>
    obtain ⟨u,w⟩ := empty t q
    simp [Potential,u,w]
  | succ H ih =>
    obtain ⟨u,w⟩ := ih (by omega)
    have s := advance u w (exchange t p h)
    exact ⟨s,linear s (c _ h)⟩

end Ternary.HyacinthIntegral
