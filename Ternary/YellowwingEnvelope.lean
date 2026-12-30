import Ternary.YellowwingTogether

/-! A tangent at the scale of the mean. -/
namespace Ternary.Yellowwing
open Lower Chart
set_option maxHeartbeats 5840000
set_option maxRecDepth 5846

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

theorem envelope (d a : Nat) {s t : Nat} (hs : 9*t ≤ 8*s) :
    3*d*t^2*a ≤ a*stake d s a + 2*d*t^3 := by
  unfold stake
  by_cases e : a≤s
  · rw [Nat.min_eq_right e]
    have := Nat.mul_le_mul_left (d*(a+2*t)) (sq_amgm a t)
    grind
  rw [Nat.min_eq_left (by omega)]
  have := Nat.mul_le_mul_left (d*t) (sq_amgm (3*a) (4*t))
  have := Nat.mul_le_mul_left (d*a^2) hs
  grind

/-- Two separate cutoffs and a tangent at the expected degree. -/
theorem dual_cut (h : Double L) {s t r : Nat} (hs : 9*t ≤ 8*s) (hr : 11*s ≤ 8*r) :
    (3*d*t^2)*Brant.tally (degree L) ≤ exposure L r + d*t^3*mass L := by
  have g (x : Window d) : (3*d*t^2)*degree L x ≤
      degree L x * stake d s (degree L x) + (d*t^3)*countAt L x := by
    by_cases e : degree L x=0
    · rw [e,Nat.mul_zero]; exact Nat.zero_le _
    have := Nat.mul_le_mul_left (d*t^3) (supported h x (Nat.pos_of_ne_zero e))
    have := envelope d (degree L x) hs
    grind
  have e := census_mono 1 1 g
  simp only [census_add,census_mul] at e
  exact Nat.le_trans e (Nat.add_le_add_right (preserved L hr) _)

theorem full_scale {d W M K S t : Nat} (hs : 128*M ≤ W)
    (hu : t*M ≤ 6*W) (hl : 6*W ≤ (t+1)*M)
    (hk : 6*W ≤ 3*M+2*K)
    (hc : 3*d*t^2*K ≤ S+d*t^3*M) :
    106*d*W^3 ≤ M^2*S := by
  have a : 759*W+256*(t*M) ≤ 768*K := by omega
  have := Nat.mul_le_mul_left (d*t^2) a
  have e : 759*d*t^2*W ≤ 256*S := by grind
  rw [Nat.add_mul,Nat.one_mul] at hl
  have g : 767*W ≤ 128*(t*M) := by omega
  have g2 := Nat.pow_le_pow_left g 2
  have := Nat.mul_le_mul_left (759*d*W) g2
  have := Nat.mul_le_mul_left (16384*M^2) e
  have q : 0 ≤ d*W^3 := Nat.zero_le _
  grind

end Ternary.Yellowwing
