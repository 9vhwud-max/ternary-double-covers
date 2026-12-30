import Ternary.TawnyeyeTrade

/-! Improved exponent on the full sparse range, and the converse. -/
namespace Ternary.Tawnyeye
open Lower Chart
set_option maxHeartbeats 5860000
set_option maxRecDepth 5866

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
open Lackey

theorem sparse (h : Double L) (hd : 1≤d) {a b : Nat}
    (ha : b*d*storms L ≤ a*(2^d*L.length)) :
    b*(2^d)^5 ≤ (2*b+16*a)*d^4*L.length^5 := by
  have he := Nat.mul_le_mul_left b (all_covers h hd)
  have hc := Nat.mul_le_mul_left (16*d^4*(2^d*L.length)^4) ha
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^5 from Nat.pow_pos (Nat.pow_pos (by decide)))
  grind

theorem forced_mass {d W M H a : Nat} (hd : 0<d) (hp : 0<M)
    (hc : W^5 ≤ 2*d^4*M^5+16*d^5*M^4*H) (hs : d*M ≤ a*W) (ha : 4*a^5 ≤ d) :
    M ≤ 32*a^5*H := by
  have := Nat.pow_le_pow_left hs 5
  have := Nat.mul_le_mul_left (a^5) hc
  have := Nat.mul_le_mul_left (d^4*M^5) ha
  apply Nat.le_of_mul_le_mul_left _ (show 0<d^5*M^4 from Nat.mul_pos
    (Nat.pow_pos hd) (Nat.pow_pos hp))
  grind

theorem abundance (h : Double L) (hd : 1≤d) {a : Nat}
    (hs : d*L.length ≤ a*2^d) (ha : 4*a^5 ≤ d) :
    2^d*L.length ≤ 32*a^5*storms L := by
  have hp : 0<mass L := by
    have g := enough h
    have wp : 0<4^d := Nat.pow_pos (by decide)
    apply Nat.pos_of_ne_zero
    intro e; rw [e,Nat.mul_zero] at g; omega
  rw [show mass L = 2^d*L.length from pure_count L] at hp
  apply forced_mass hd hp (all_covers h hd) _ ha
  have := Nat.mul_le_mul_left (2^d) hs
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.Tawnyeye
