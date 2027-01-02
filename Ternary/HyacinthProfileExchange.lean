import Ternary.HyacinthProfileSum

/-! Exact transfer identity after averaging arbitrarily many sites. -/
namespace Ternary.HyacinthProfile
open Cycle Lift
set_option maxHeartbeats 18310000
set_option maxRecDepth 18316

open Lower Chart
variable {q m d H Y Z : Nat}
open HyacinthScale
open HyacinthAtom
open HyacinthShell
open HyacinthIdentity
variable {T : (Nat → Nat) → Nat}
theorem exchange (t : Additive T) (p : Scale q m) (h : H+1≤m) :
    (H+1)*(H+2)*T (credit q (H+1)) + q*T (debit H) =
    (H+1)*(H+2)*T (credit q H) + q*T (debit (H+1)) := by
  rw [←t,←t]
  exact congrArg T (funext (each p h))

end Ternary.HyacinthProfile
