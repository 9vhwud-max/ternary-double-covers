import Ternary.AuroraAtlas

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {A : Bands d}

/-- Units are thirtieths of the pure-hole price. The table also
covers larger numbers of components, with no dependence assumptions. -/
def menu (a b : Nat) : Nat :=
  if b % 2 = 0 then
    if a=0 then 5 else if a=1 then 6 else 0
  else if a=0 then 25 else if a≤2 then 30 else 36

theorem feasible : Valid 30 menu := by
  intro a b
  unfold menu
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ 3≤a by omega) with e|e|e|e <;>
    by_cases t : b%2=0
  all_goals
    repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
  all_goals omega

/-- Cost of any valid table over any number of five-axis bands. -/
theorem tariff (w : Five L) (q : Covers L A) {K} {f} (v : Valid K f) :
    1024^A.length * (K*census 1 1 (Junction.bill L) + 6*census 1 1 (voidFee L A f)) ≤
      6*(billOf A.length f * 4^d) := by
  have t := Nat.mul_le_mul_left (1024^A.length) (transfer w q v)
  rw [Nat.mul_left_comm _ 6,grid A q.1] at t;exact t

set_option maxHeartbeats 12000000 in
theorem costs : billOf 0 menu = 5 ∧ billOf 1 menu = 15283 ∧
    billOf 2 menu = 16766945 ∧ billOf 3 menu = 17490018319 := by
  decide +kernel

theorem two (w : Five L) (q : Covers L A) (r : A.length ≤ 2) :
    5242880*census 1 1 (Junction.bill L) + 1048576*census 1 1 (voidFee L A menu) ≤
      16766945*4^d := by
  have t := tariff w q feasible
  rcases (by omega : A.length=0 ∨ A.length=1 ∨ A.length=2) with e|e|e
  · rw [e,costs.1] at t;omega
  · rw [e,costs.2.1] at t;omega
  rw [e,costs.2.2.1] at t;omega

theorem three (w : Five L) (q : Covers L A) (r : A.length ≤ 3) :
    5368709120*census 1 1 (Junction.bill L) + 1073741824*census 1 1 (voidFee L A menu) ≤
      17490018319*4^d := by
  by_cases e : A.length ≤ 2
  · have := two w q e;omega
  have t := tariff w q feasible
  rw [show A.length=3 by omega,costs.2.2.2] at t;omega

end Ternary.Aurora
