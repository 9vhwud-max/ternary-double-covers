import Ternary.WhistlingduckSplit

/-! A three-quarter exponent and a forced population of heavy windows. -/
namespace Ternary.Whistlingduck
open Lower Chart
set_option maxHeartbeats 5990000
set_option maxRecDepth 5996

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
open Snowcrest

/-- The hypothesis and conclusion use only natural numbers. -/
theorem sparse (h : Double L) (hd : 1≤d) {a b : Nat}
    (e : d^3*(b*storms L)^2 ≤ (a*(2^d*L.length))^2) :
    (b*2^d)^4 ≤ d^3*((7*b+a)*L.length)^4 := by
  have t := trade h hd (a:=a*(2^d*L.length)) (b:=b) e
  rw [show mass L=2^d*L.length from pure_count L,
      show 4^d=2^d*2^d by rw [←Nat.mul_pow],
      show b*(2^d*2^d)=2^d*(b*2^d) by ac_rfl,
      show 7*b*(2^d*L.length)+a*(2^d*L.length)=2^d*((7*b+a)*L.length) by grind,
      Nat.mul_pow (2^d),Nat.mul_pow (2^d),Nat.mul_left_comm (d^3)] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.pow_pos (Nat.pow_pos (by decide)))

theorem no_heavy (h : Double L) (hd : 1≤d) (e : storms L=0) :
    (2^d)^4 ≤ d^3*(7*L.length)^4 := by
  simpa using sparse h hd (a:=0) (b:=1) (by simp [e])

theorem forced {D S T W M H : Nat} (hd : 0 < D) (l : S^4 ≤ D) (u : D ≤ T^4)
    (p : T*W ≤ 7*T*S*M+D*H) (m : D*(14*M)^4 ≤ W^4) :
    W^4 ≤ D^3*(2*H)^4 := by
  have f : S*(14*M) ≤ W := by
    have a := Nat.le_trans (Nat.mul_le_mul_right _ l) m
    rw [←Nat.mul_pow] at a
    apply Nat.le_of_not_gt
    intro z
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_left z (by decide : 4≠0)) a
  have t := Nat.mul_le_mul_left T f
  have e : T*W ≤ D*(2*H) := by grind
  have c := Nat.pow_le_pow_left e 4
  rw [Nat.mul_pow,Nat.mul_pow D] at c
  have g := Nat.mul_le_mul_right (W^4) u
  apply Nat.le_of_mul_le_mul_left _ hd
  grind

theorem heavy_floor (h : Double L) (hd : 1≤d)
    (m : d^3*(14*mass L)^4 ≤ (4^d)^4) :
    (4^d)^4 ≤ d^9*(2*storms L)^4 := by
  obtain ⟨Q,l,g,p⟩ := floor_bound h hd
  rw [show d^9=(d^3)^3 by grind]
  apply forced (Nat.pow_pos hd) _ _ p m
  · have := Nat.pow_le_pow_left l 3
    grind
  have := Nat.pow_le_pow_left (Nat.le_of_lt g) 3
  grind

end Ternary.Whistlingduck
