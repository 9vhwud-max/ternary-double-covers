import Ternary.SnowcrestRoot

/-! A uniform inequality with both rounding directions. -/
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

theorem fine (h : Double L) (hd : 1≤d) (l : Q^4 ≤ d) (g : d < (Q+1)^4) :
    (Q+1)^3*4^d ≤ 7*(Q+1)^3*Q^3*mass L+d^3*haze L := by
  have qp : 1 ≤ Q := by
    by_cases e : Q=0
    · subst Q; omega
    omega
  by_cases e : Q < 135
  · have u := Nat.mul_le_mul_right (mass L) (small_floor qp e g)
    have v := Nat.le_trans (Lackey.twenty_units h) u
    have f : 4^d ≤ 7*Q^3*mass L := by grind
    have w := Nat.mul_le_mul_left ((Q+1)^3) f
    apply Nat.le_trans _ (Nat.le_add_right ..)
    grind
  obtain ⟨lo,u,c⟩ := round_floor (by omega) l g
  have z := Nat.mul_le_mul_left ((Q+1)^3) (priced h hd (by omega) u lo)
  have t := Nat.mul_le_mul_right (d^3*haze L) c
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < 36*Q^3 from Nat.mul_pos (by decide) (Nat.pow_pos qp))
  grind

theorem floor_bound (h : Double L) (hd : 1≤d) :
    ∃ Q : Nat, Q^4 ≤ d ∧ d < (Q+1)^4 ∧
      (Q+1)^3*4^d ≤ 7*(Q+1)^3*Q^3*mass L+d^3*haze L := by
  obtain ⟨Q,l,g⟩ := fourth d
  exact ⟨Q,l,g,fine h hd l g⟩

end Ternary.Snowcrest
