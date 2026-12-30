import Ternary.BluecapRegimes

/-! A fifth-power price with a heavy-window correction. -/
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

theorem windows (h : Double L) (hd : 1≤d) :
    (4^d)^6 ≤ 2*d^4*4^d*(mass L)^5+6*d^6*(mass L)^5*haze L := by
  by_cases e : 4^d≤64*mass L
  · have := Nat.mul_le_mul_left (4^d) (low_ratio hd e (enough h))
    have q : 0 ≤ 6*d^6*(mass L)^5*haze L := Nat.zero_le _
    grind
  let r := 5*4^d / mass L
  have mp : 0 < mass L := by
    have b := enough h
    have wp : 0<4^d := Nat.pow_pos (by decide)
    apply Nat.pos_of_ne_zero
    intro z; rw [z,Nat.mul_zero] at b; omega
  have hu : r*mass L ≤ 5*4^d := Nat.div_mul_le_self ..
  have hl : 5*4^d ≤ (r+1)*mass L := by
    have hr := Nat.mod_lt (5*4^d) mp
    have he := Nat.div_add_mod (5*4^d) (mass L)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm r]
    unfold r
    omega
  obtain ⟨sm,tm⟩ := Cloudfinch.upper h hd r
  exact high_ratio hd (by omega) hu hl (requests_total h) (four_haze L)
    (Cloudfinch.lower h r) sm tm

/-- No hypothesis on heavy windows in the tradeoff itself. -/
theorem tradeoff (h : Double L) (hd : 1≤d) :
    (4^d)^6 ≤ 2*d^4*4^d*(2^d*L.length)^5+6*d^6*(2^d*L.length)^5*storms L := by
  have e := windows h hd
  rw [show mass L = 2^d*L.length from pure_count L] at e
  exact e

end Ternary.Bluecap
