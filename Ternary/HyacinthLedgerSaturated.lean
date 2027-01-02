import Ternary.HyacinthAverageEquality

/-! One saturated cutoff after the next preserves equality. -/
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
theorem saturated (t : Additive T) (p : Scale q m)
    (c : ∀ i, i≤m → T (debit i)=i*q) (h : H≤m) :
    (H+1)*T (credit q H)=H*q*q := by
  induction H with
  | zero => simp [(empty t q).2]
  | succ H ih =>
    have g : H≤m := by omega
    have e := exchange t p h
    rw [c _ h,c _ g] at e
    have k := congrArg ((H+2)*·) (ih g)
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos H)
    grind

end Ternary.HyacinthLedger
