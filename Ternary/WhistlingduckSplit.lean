import Ternary.WhistlingduckFourth

/-! Homogeneous bound under a rational heavy-window budget. -/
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

theorem exact_split {D S T W M H a b : Nat} (hd : 0<D) (u : S^4 ≤ D) (v : D≤T^4)
    (p : T*W ≤ 7*T*S*M+D*H) (e : D*(b*H)^2 ≤ a^2) :
    (b*W)^4 ≤ D*(7*b*M+a)^4 := by
  let x := S*(7*b*M)
  let y := b*W-x
  have px : x^4 ≤ D*(7*b*M)^4 := by
    unfold x
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ u
  have py : T*y ≤ D*(b*H) := by
    have g := Nat.mul_le_mul_left b p
    have l : T*(b*W) ≤ T*x+D*(b*H) := by unfold x; grind
    unfold y
    rw [Nat.mul_sub]
    omega
  apply Nat.le_trans _ (add_fourth px (by_heavy hd v py e))
  apply Nat.pow_le_pow_left
  unfold y; omega

theorem trade (h : Double L) (hd : 1≤d) {a b : Nat}
    (e : d^3*(b*haze L)^2 ≤ a^2) :
    (b*4^d)^4 ≤ d^3*(7*b*mass L+a)^4 := by
  obtain ⟨Q,l,g,p⟩ := floor_bound h hd
  apply exact_split (Nat.pow_pos hd) _ _ p e
  · have := Nat.pow_le_pow_left l 3
    grind
  have := Nat.pow_le_pow_left (Nat.le_of_lt g) 3
  grind

end Ternary.Whistlingduck
