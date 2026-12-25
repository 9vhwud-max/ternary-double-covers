import Ternary.GrebeReceipt

/-! Replace a truncated tilt by two signed parts and include the nonempty-window charge. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
def major (d k s : Nat) :=
  104*(2*d+6)^2 + 1664*s^2 + 1376*k*s + 416*k^2 + 144*k + 400 + 351*(2*d+6)
def minor (d k s : Nat) :=
  344*k*(2*d+6) + 832*(2*d+6)*s + 1404*s

theorem unclipped (k : Nat) (c : Window d) :
    main (tilt c) k + 351*tilt c + minor d k (stars c) ≤
      major d k (stars c) + 344*k*tilt c := by
  unfold tilt main major minor
  rcases Nat.le_total (4*stars c) (2*d+6) with h|h
  · have ht := Nat.sub_add_cancel h
    have := congrArg (fun x => x^2) ht
    have := congrArg (k * ·) ht
    have := congrArg (stars c * ·) ht
    grind
  · rw [Nat.sub_eq_zero_of_le h]
    have := Flag.square (208*(2*d+6)+351) (208*(4*stars c))
    have := Nat.mul_le_mul_left k h
    grind

def tax (L : List (Box d)) (c : Window d) :=
  3*tilt c*quota L c + 1152*tilt c

noncomputable def claim (L : List (Box d)) (b : Box d) (c : Window d) :=
  117*(tax L c + 88*collect L c b + 768*(goodN L c + net L b c)) +
    384*minor d (pairs b) (stars c)
def limit (L : List (Box d)) (b : Box d) (c : Window d) :=
  384*major d (pairs b) (stars c) + 117*(88*spend L c b)

theorem price (h : Double L) (hb : b ∈ units L c) :
    pairs b*(claim L b c) + 117*96*(pairs b*(8*(pairs b*goodN L c))) ≤
      pairs b*(limit L b c) + 117*96*(13*pairs b*(goodN L c)^2+2*power L b c) := by
  have := receipt (tilt c) h hb
  have := Nat.mul_le_mul_left (384*pairs b) (unclipped (pairs b) c)
  unfold claim limit tax
  grind

end Ternary.Grebe
