import Ternary.SnowcrestCollect

/-! Exact integer rounding of the fourth root. -/
namespace Ternary.Snowcrest
open Lower Chart
set_option maxHeartbeats 5980000
set_option maxRecDepth 5986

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

/-- No real analysis or extraction of algebraic numbers is needed. -/
theorem fourth (d : Nat) : ∃ Q : Nat, Q^4 ≤ d ∧ d < (Q+1)^4 := by
  induction d with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ d ih =>
    obtain ⟨Q,l,u⟩ := ih
    by_cases e : d+1 < (Q+1)^4
    · exact ⟨Q,by omega,e⟩
    refine ⟨Q+1,by omega,?_⟩
    have t : (Q+1)^4 < (Q+1+1)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega

theorem small_floor (p : 1 ≤ Q) (q : Q < 135) (g : d < (Q+1)^4) :
    d+80 ≤ 140*Q^3 := by
  by_cases e : Q≤5
  · have a := Nat.mul_le_mul_right (Q^3) e
    have b := Nat.mul_le_mul_right (Q^2) p
    have c := Nat.mul_le_mul_right Q p
    grind
  have a := Nat.mul_le_mul_right (Q^3) (show Q≤134 by omega)
  have b := Nat.mul_le_mul_right (Q^2) (show 6≤Q by omega)
  have c := Nat.mul_le_mul_right Q (show 6≤Q by omega)
  grind

theorem round_floor (p : 135 ≤ Q) (lo : Q^4 ≤ d) (g : d < (Q+1)^4) :
    100*Q^2 ≤ d ∧ 100*d ≤ 103*Q^4 ∧ 35*(Q+1)^3 ≤ 36*Q^3 := by
  have e := Nat.mul_le_mul_right (Q^2) (Nat.pow_le_pow_left p 2)
  have a := Nat.mul_le_mul_right (Q^3) p
  have b := Nat.mul_le_mul_right (Q^2) p
  have c := Nat.mul_le_mul_right Q p
  constructor
  · grind
  constructor <;> grind

end Ternary.Snowcrest
