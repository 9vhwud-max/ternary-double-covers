import Ternary.AuroraSeries

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

theorem boundary (r : Nat) :
    35*billOf r alternator < 190*1024^r ↔ r ≤ 3 := by
  have t := closed r
  by_cases h : r ≤ 3
  · rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl <;> omega
  have k (m : Nat) : 7*538^(4+m) ≤ 1024^(4+m) := by
    induction m with
    | zero => decide +kernel
    | succ n ih =>
      rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  have a := k (r-4)
  rw [show 4+(r-4)=r by omega] at a
  omega

end Ternary.Aurora
