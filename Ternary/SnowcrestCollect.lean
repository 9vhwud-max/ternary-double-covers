import Ternary.SiberianjayBalance

/-! Removing the common positive scale. -/
namespace Ternary.Snowcrest
open Lower Chart
set_option maxHeartbeats 5980000
set_option maxRecDepth 5986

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
open Siberianjay

/-- A parameterized conclusion retaining the exact third power of the dimension. -/
theorem collect {Y W : Nat} (hd : 1≤d) (p : 10 ≤ Q)
    (e : Y ≤ 233*Q^6*d*M + 35*d^4*H)
    (t : 24*d*(12*Q^3)*W ≤ 8*Y+(12*d*(12*Q^3)+d*(12*Q^3)^2)*M) :
    36*Q^3*W ≤ 252*Q^6*M+35*d^3*H := by
  have g := Nat.mul_le_mul_left (Q^3*d*M) (Nat.pow_le_pow_left p 3)
  have u := Nat.zero_le (Q^3*d*M)
  apply Nat.le_of_mul_le_mul_left _ (show 0<8*d by omega)
  grind

theorem priced (h : Double L) (hd : 1≤d) (p : 10 ≤ Q)
    (g : 100*d ≤ 103*Q^4) (lo : 100*Q^2 ≤ d) :
    36*Q^3*4^d ≤ 252*Q^6*mass L+35*d^3*haze L := by
  have t := demand_floor h (12*Q^3)
  rw [show 3*(12*Q^3)=36*Q^3 by grind] at t
  exact collect hd p (Siberianjay.total h hd p g lo) t

end Ternary.Snowcrest
