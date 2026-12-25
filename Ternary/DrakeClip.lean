import Ternary.DrakeReceipt

/-! Replace a truncated tilt by two honest polynomials. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
/-- Keep the two signs separate; the argument is entirely in natural numbers. -/
def major (d k s : Nat) :=
  87*(2*d+6)^2 + 1392*s^2 + 1104*k*s + 348*k^2 + 232*k
def minor (d k s : Nat) :=
  276*k*(2*d+6) + 696*(2*d+6)*s

theorem clip_price (k : Nat) (c : Window d) :
    mainCost (tilt c) k + minor d k (stars c) ≤
    major d k (stars c) + 276*k*tilt c := by
  unfold tilt mainCost major minor
  rcases Nat.le_total (4*stars c) (2*d+6) with h|h
  · have ht := Nat.sub_add_cancel h
    have := congrArg (fun x => x^2) ht
    have := congrArg (k * ·) ht
    have := congrArg (stars c * ·) ht
    grind
  · rw [Nat.sub_eq_zero_of_le h]
    have := twice (2*d+6) (4*stars c)
    have := Nat.mul_le_mul_left k h
    grind

theorem invoice (h : Double L) (c : Window d) (b : Box d) (hb : b ∈ units L c) :
    29*(45*tilt c*quota L c +
      64*(180*(pairs b * goodN L c) + 168*goodN L c + 100*(excluded L c b)^2) +
      1440*collect L c b) + 1440*minor d (pairs b) (stars c) ≤
    1440*major d (pairs b) (stars c) +
      29*(64*(290*(goodN L c)^2)+1440*spend L c b) := by
  have := one_receipt (tilt c) h c b hb
  have := clip_price (pairs b) c
  omega

end Ternary.Drake
