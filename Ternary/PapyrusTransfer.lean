import Ternary.RosewingField

/-! Rounded error coefficients and an explicit threshold at 101/4. -/
namespace Ternary.Papyrus
open Lower Chart
set_option maxHeartbeats 6340000
set_option maxRecDepth 6346

open Rosewing
open Kiskadee (direct linear)

variable {d : Nat} {L : List (Box d)}

/-- Divide all four parameters by 6300, rounding up only error coefficients. -/
theorem reduced : Anhinga.Local 59 28 235 6960 := by
  intro n W I Q
  have t := linear_field Q
  rw [Nat.mul_assoc] at t ⊢
  omega

def correction (a : Nat) := Anhinga.correction 59 28 235 6960 a

theorem finite_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    12*direct 59 a*2^d ≤ ((linear 28 235 a+1)*d+correction a)*L.length :=
  Anhinga.local_finite reduced (by decide) h ha

theorem from_margin (h : Double L) {a p q : Nat} (ha : 1≤a)
    (t : p*correction a+p*236*d+p*28*(2*a+1)*d ≤ q*708*(2*a+1)*d) :
    p*2^d≤q*d*L.length := by
  have e : 0<12*direct 59 a :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))
  apply Euphonia.spend_margin e (finite_bound h ha)
  unfold linear direct
  grind

theorem threshold (h : Double L) (hd : 101*correction 3000≤168*d) :
    101*2^d≤4*d*L.length :=
  from_margin h (a:=3000) (by decide) (by omega)

end Ternary.Papyrus
