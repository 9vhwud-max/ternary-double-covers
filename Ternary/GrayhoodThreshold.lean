import Ternary.GrayhoodSiblings

/-! A uniform lower bound on the new directional moment. -/
namespace Ternary.Grayhood
open Lower Chart
set_option maxHeartbeats 5810000
set_option maxRecDepth 5816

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

noncomputable def pledged (L : List (Box d)) (r : Nat) :=
  Brant.tally (fun x => degree L x * stake d r (degree L x))

noncomputable def exposure (L : List (Box d)) (r : Nat) :=
  Brant.tally (fun x => sumI (fun k => share L r k x))

theorem retain (L : List (Box d)) (r : Nat) : 8*pledged L r ≤ 11*exposure L r := by
  have t := sumI_mono (sibling_sum L r)
  rw [sumI_mul,sumI_mul,←tally_axes (fun x k => invested L r k x),
      ←tally_axes (fun x k => share L r k x)] at t
  simp only [invested,axis_mul] at t
  exact t

theorem stake_tangent (d r A : Nat) :
    12*d*r^2*A ≤ 4*(A * stake d r A) + 9*d*r^3 := by
  unfold stake
  by_cases h : A≤r
  · rw [Nat.min_eq_right h]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 0 ≤ d*A^3 := Nat.zero_le _
    have b : 0 ≤ d*A^2*s := Nat.zero_le _
    have c : 0 ≤ d*A*s^2 := Nat.zero_le _
    have g : 0 ≤ d*s^3 := Nat.zero_le _
    grind
  rw [Nat.min_eq_left (by omega)]
  have hi := Nat.mul_le_mul_left (d*r) (sq_amgm (2*A) (3*r))
  grind

theorem pledge_bound (h : Double L) (r : Nat) :
    (24*d*r^2)*Brant.tally (degree L) ≤ 8*pledged L r + 9*d*r^3*mass L := by
  have t (x : Window d) : (24*d*r^2)*degree L x ≤
      8*(degree L x * stake d r (degree L x)) + (9*d*r^3)*countAt L x := by
    by_cases e : degree L x=0
    · rw [e,Nat.mul_zero]; exact Nat.zero_le _
    have := Nat.mul_le_mul_left (9*d*r^3) (supported h x (Nat.pos_of_ne_zero e))
    have := stake_tangent d r (degree L x)
    grind
  have e := census_mono 1 1 t
  simp only [census_add,census_mul] at e
  exact e

theorem exposure_floor (h : Double L) {r : Nat} (hs : 64*mass L ≤ 4^d)
    (hu : r*mass L ≤ 5*4^d) (hl : 5*4^d ≤ (r+1)*mass L) :
    58*d*(4^d)^3 ≤ (mass L)^2 * exposure L r := by
  have := threshold hs hu hl (requests_total h) (pledge_bound h r)
  have := Nat.mul_le_mul_left ((mass L)^2) (retain L r)
  have q : 0 ≤ d*(4^d)^3 := Nat.zero_le _
  grind

end Ternary.Grayhood
