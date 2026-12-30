import Ternary.CloudfinchThreshold

/-! Optimized separation of the heavy term. -/
namespace Ternary.Bluecap
open Lower Chart
set_option maxHeartbeats 5790000
set_option maxRecDepth 5796

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza
open Cloudfinch

theorem price_square (a b c : Nat) :
    2*(a+b+c)^2 ≤ 12*a^2+12*b^2+3*c^2 := by
  have := sq_amgm (2*(a+b)) c
  have := sq_amgm a b
  grind

/-- Terms with heavy windows stay separate until the very end. -/
theorem square_cap {d M W H T R S : Nat}
    (small : 64*M ≤ W) (hh : 4*H ≤ M) (pr : 64*(R*M) ≤ 321*W)
    (ht : 2*T^2 ≤ d^2*M*(50*R*d^4*M+256*d^6*H))
    (hs : S ≤ 42*d^3*M+128*d^4*H+8*T) :
    S^2 ≤ 6400*d^2*(2*d^4*W*M+6*d^6*M*H) := by
  have q := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)
  have ex := Nat.le_trans q (price_square (42*d^3*M) (128*d^4*H) (8*T))
  have a := Nat.mul_le_mul_left (d^6*M) small
  have b := Nat.mul_le_mul_left (d^8*H) hh
  have t := Nat.mul_le_mul_left (d^6*M) pr
  have c := Nat.mul_le_mul_left 96 ht
  have fx : 0 ≤ d^6*W*M := Nat.zero_le _
  have hx : 0 ≤ d^8*M*H := Nat.zero_le _
  grind

end Ternary.Bluecap
