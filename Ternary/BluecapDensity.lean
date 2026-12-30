import Ternary.BluecapTrade

/-! Fifth-power bounds at low heavy density and a converse lower bound on heavy sites. -/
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

/-- The heavy density can be measured against the whole space of windows. -/
theorem density (h : Double L) (hd : 1≤d) {a b : Nat}
    (ha : b*d^2*storms L ≤ a*4^d) :
    b*(2^d)^5 ≤ (2*b+6*a)*d^4*L.length^5 := by
  have he := Nat.mul_le_mul_left b (tradeoff h hd)
  have hc := Nat.mul_le_mul_left (6*d^4*(2^d*L.length)^5) ha
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  rw [h4] at he hc
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^7 from Nat.pow_pos (Nat.pow_pos (by decide)))
  grind

theorem no_heavy (h : Double L) (hd : 1≤d) (ha : storms L=0) :
    (2^d)^5 ≤ 2*d^4*L.length^5 := by
  have e := density h hd (b:=1) (a:=0) (by simp [ha])
  simpa using e

theorem force_heavy (h : Double L) (hd : 1≤d)
    (small : 4*d^4*L.length^5 ≤ (2^d)^5) :
    4^d ≤ 3*d^2*storms L := by
  have he := tradeoff h hd
  have hp := Nat.mul_le_mul_left ((2^d)^5) small
  have g : 4*d^4*(2^d*L.length)^5 ≤ (4^d)^5 := by
    have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
    rw [h4]; grind
  have a := Nat.mul_le_mul_left (4^d) g
  have b := Nat.mul_le_mul_left (3*d^2*storms L) g
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4^d)^5 from Nat.pow_pos (Nat.pow_pos (by decide)))
  grind

end Ternary.Bluecap
