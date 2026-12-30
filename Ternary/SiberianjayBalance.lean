import Ternary.SiberianjayArrival

/-! The demand upper bound with the fourth power kept exact. -/
namespace Ternary.Siberianjay
open Lower Chart
set_option maxHeartbeats 5970000
set_option maxRecDepth 5976

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer
open Goosefinch
open Lightwing
open Cloudfinch
open Orangebreast
variable {Q M H : Nat}

theorem scale_demand (p : 10 ≤ Q) (g : 100*d ≤ 103*Q^4) (lo : 100*Q^2 ≤ d)
    {Y E F : Nat}
    (y : 7*Q*Y ≤ 7*Q*E + (7*Q*d+(36*Q^3+2)*d)*F)
    (e : E ≤ 194*Q^6*d*M+34*d^4*H)
    (f : F ≤ 7*d*M+16*d^2*H) :
    Y ≤ 233*Q^6*d*M + 35*d^4*H := by
  have yp := Nat.mul_le_mul_left (7*Q) e
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right d (headroom p)) f
  rw [Nat.add_mul (7*Q)] at b
  have em := Nat.mul_le_mul_right (Q^3*d*M) g
  have eh := Nat.mul_le_mul_right (Q*d^3*H) lo
  have nm := Nat.zero_le (Q^7*d*M)
  have nh := Nat.zero_le (Q^3*d^3*H)
  apply Nat.le_of_mul_le_mul_left _ (show 0<7*Q by omega)
  grind

theorem total (h : Double L) (hd : 1 ≤ d) (p : 10 ≤ Q)
    (g : 100*d ≤ 103*Q^4) (lo : 100*Q^2 ≤ d) :
    demand L (36*Q^3) ≤ 233*Q^6*d*mass L + 35*d^4*haze L := by
  have t := arrival_bound h hd (7*Q) (36*Q^3) (90*Q^2*d)
  have u := cleared p (penalty_bound h hd (7*Q) (36*Q^3))
  have e := scale_arrivals hd p g t u
  exact scale_demand p g lo (demand_bound h hd _ _) e (scratch_bound h)

end Ternary.Siberianjay
