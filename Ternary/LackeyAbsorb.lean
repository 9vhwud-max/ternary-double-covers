import Ternary.LackeyRound

/-! Absorbing the square of the heavy correction. -/
namespace Ternary.Lackey
open Lower Chart
set_option maxHeartbeats 5850000
set_option maxRecDepth 5856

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
open Bluecap
open Tigerfinch
open Grayhood
open Tangara
open Topknot
open Yellowwing

theorem compress (a b : Nat) :
    2*(a+b)^2 ≤ 6*a^2+3*b^2 := by
  have := sq_amgm (2*a) b
  grind

theorem fixed_square {d M H G : Nat} (hd : 2400≤d) (hg : 2*G≤d)
    (hh : 4*H≤M) :
    (42*d^3*M+128*G*d^3*H)^2 ≤
      1764*d^6*M^2 + 2053*G*d^7*M*H := by
  have a := Nat.mul_le_mul_left (5*G*d^6*M*H) hd
  have b := Nat.mul_le_mul_left (2048*G*d^6*H) (Nat.mul_le_mul hg hh)
  have q : 0 ≤ G*d^6*M*H := Nat.zero_le _
  grind

theorem collapse {d W M H G S T : Nat}
    (hd : 2400≤d) (hg : 2*G≤d) (hh : 4*H≤M)
    (hs : 128*M≤W) (gu : 128*(G*M) ≤ 1193*W)
    (ft : S ≤ 42*d^3*M+128*G*d^3*H+8*T)
    (st : 2*T^2 ≤ d^2*M*(50*G*d^4*M+256*G*d^5*H)) :
    S^2 ≤ 106^2*d^2*W*(2*d^4*M+16*d^5*H) := by
  have a := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ft 2)
  have b := Nat.le_trans a (compress (42*d^3*M+128*G*d^3*H) (8*T))
  have c := fixed_square hd hg hh
  have e := Nat.mul_le_mul_left 96 st
  have g := Nat.mul_le_mul_left (d^6*M) hs
  have p := Nat.mul_le_mul_left (d^6*M) gu
  have q := Nat.mul_le_mul_left (d^7*H) gu
  have u : 0 ≤ d^6*M*W := Nat.zero_le _
  have v : 0 ≤ d^7*H*W := Nat.zero_le _
  grind

end Ternary.Lackey
