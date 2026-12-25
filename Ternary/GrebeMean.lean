import Ternary.GrebeMove

/-! The exact first moment, two quadratic bounds and the rank polynomial. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
open Drake (mix mix_add mix_const mix_mul mix_one mix_two mixLayer_total mixLayer_units)
theorem tilt_total (P Q : Nat) (p : P=d+19) (q : Q=d+11) :
    (d*(d+13)+78)*(P+3*Q)^d ≤ (d+13)*census (d:=d) P Q tilt := by
  have ht := census_mono P Q (fun c : Window d =>
    show 2*d+6 ≤ tilt c + 4*stars c by unfold tilt; omega)
  rw [census_const,census_add,census_mul] at ht
  have he := mixLayer_total P Q (fun s => s) d
  change census P Q (d:=d) stars = _ at he
  rw [he] at ht
  have h1 := mix_one P (3*Q) d 0
  have := Nat.mul_le_mul_left (d+13) ht
  subst P Q
  grind

private theorem bias (k n P Q : Nat) (p : P=k+n+19) (q : Q=k+n+11) :
    (2*n+6)^2*(P+Q)^2 + 16*((n*P)^2+n*P*Q) ≤
      8*(2*n+6)*(P+Q)*n*P+(4*n+36)*(P+Q)^2 := by
  subst P Q
  grind

theorem central (k n P Q : Nat) (p : P=k+n+19) (q : Q=k+n+11) :
    (2*n+6)^2*(P+Q)^n + 16*mix P Q n (fun s => s^2) 0 ≤
      8*(2*n+6)*mix P Q n (fun s => s) 0 + (4*n+36)*(P+Q)^n := by
  have h := mix_one P Q n 0
  have g := mix_two P Q n 0
  have hp : 0<P+Q := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hp)
  have := Nat.mul_le_mul_right ((P+Q)^n) (bias k n P Q p q)
  have := congrArg (fun x => 8*(2*n+6)*(P+Q)*x) h
  grind

/-- The factor d+15 retains the signed first moment, including its rank dependence. -/
def G (d k : Nat) :=
  (d+15)*(144*k^2+286*k+416*d+3442) + (576*k+2808)*(k+15)

theorem expectation (k n d P Q : Nat) (hk : d=k+n) (p : P=d+19) (q : Q=d+11) :
    (d+15)*mix P Q n (major d k) 0 ≤
      G d k*(P+Q)^n + (d+15)*mix P Q n (minor d k) 0 := by
  have hv := Nat.mul_le_mul_left (104*(d+15)) (central k n P Q (by omega) (by omega))
  have hm := congrArg (fun x => 2*(72*k+351)*x) (mix_one P Q n 0)
  unfold major minor G
  simp only [mix_add,mix_const,mix_mul]
  rw [mix_mul P Q n (1376*k) (fun s => s), mix_mul P Q n (832*(2*d+6)) (fun s => s),
    mix_mul P Q n 1404 (fun s => s)]
  subst P Q d
  grind

end Ternary.Grebe
