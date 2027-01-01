import Ternary.LobeliaCompleteCertificate

/-! Only the error terms need to be rounded up. -/
namespace Ternary.LobeliaLimit
open Cycle Lift
set_option maxHeartbeats 17140000
set_option maxRecDepth 17146

open Lower Chart LobeliaComplete
open Kiskadee (direct linear)
variable {d : Nat} {L : List (Box d)}
/-- Round only the two error coefficients. -/
theorem reduced : Anhinga.Local 17 8 59 237 := by
  intro n W I Q
  have t := linear_field Q
  rw [Nat.mul_assoc] at t ⊢
  omega

def correction (a : Nat) := Anhinga.correction 17 8 59 237 a

theorem finite_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    12*direct 17 a*2^d ≤ ((linear 8 59 a+1)*d+correction a)*L.length :=
  Anhinga.local_finite reduced (by decide) h ha

theorem threshold (h : Double L) (hd : 509*correction 2000≤1468*d) :
    509*2^d≤20*d*L.length := by
  have e : 0<12*direct 17 2000 := by decide
  apply Euphonia.spend_margin e (finite_bound h (a:=2000) (by decide))
  unfold linear direct
  omega

end Ternary.LobeliaLimit
