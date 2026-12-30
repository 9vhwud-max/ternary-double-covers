import Ternary.CloudfinchTangent

/-! Applying a common integer price before both moment counts. -/
namespace Ternary.Cloudfinch
open Lower Chart
set_option maxHeartbeats 5780000
set_option maxRecDepth 5786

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

noncomputable def tariff (L : List (Box d)) (r : Nat) (x : Window d) :=
  quoteAt d r (degree L x)

theorem charge (h : Double L) (r : Nat) (x : Window d) :
    (24*d*r^2)*degree L x ≤ 8*(tariff L r x*(degree L x)^3) +
      (9*d*r^3)*countAt L x := by
  by_cases e : degree L x=0
  · rw [e,Nat.mul_zero]; exact Nat.zero_le _
  have g := Nat.mul_le_mul_left (9*d*r^3) (supported h x (Nat.pos_of_ne_zero e))
  have a := tangent d r (degree L x)
  unfold tariff
  grind

theorem lower (h : Double L) (r : Nat) :
    (24*d*r^2)*Brant.tally (degree L) ≤ 8*weighted L (tariff L r) +
      9*d*r^3*mass L := by
  have t := census_mono 1 1 (charge h r)
  simp only [census_add,census_mul] at t
  exact t

theorem upper (h : Double L) (hd : 1≤d) (r : Nat) :
    weighted L (tariff L r) ≤ 42*d^3*mass L+128*d^4*haze L+8*flux L (tariff L r) ∧
    2*(flux L (tariff L r))^2 ≤ d^2*mass L*(50*(r+1)*d^4*mass L+256*d^6*haze L) :=
  ⟨forward_cost h (fun x => quote_cap hd r (degree L x)),
    flux_bound h (fun x => quote_bill (degree_cap L x) r)⟩

end Ternary.Cloudfinch
