import Ternary.SnowcrestFine

/-! Comparing fourth powers without division. -/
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

theorem larger {x y a b D : Nat} (u : 0<a) (e : a*y ≤ b*x)
    (p : x^4 ≤ D*a^4) : (x+y)^4 ≤ D*(a+b)^4 := by
  have v : a*(x+y) ≤ (a+b)*x := by grind
  have t := Nat.pow_le_pow_left v 4
  rw [Nat.mul_pow,Nat.mul_pow (a+b)] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos u : 0<a^4)
  apply Nat.le_trans t
  apply Nat.le_trans (Nat.mul_le_mul_left _ p)
  exact Nat.le_of_eq (by ac_rfl)

theorem add_fourth {x y a b D : Nat} (p : x^4 ≤ D*a^4) (t : y^4 ≤ D*b^4) :
    (x+y)^4 ≤ D*(a+b)^4 := by
  by_cases e : a=0
  · subst a
    have g : x=0 := by
      by_cases h : x=0
      · exact h
      have q : 0<x^4 := Nat.pow_pos (Nat.pos_of_ne_zero h)
      rw [show D*0^4=0 by simp] at p
      omega
    simpa [g] using t
  by_cases h : a*y ≤ b*x
  · exact larger (Nat.pos_of_ne_zero e) h p
  have b0 : 0<b := by
    by_cases w : b=0
    · subst b
      have g : y=0 := by
        by_cases z : y=0
        · exact z
        have q : 0<y^4 := Nat.pow_pos (Nat.pos_of_ne_zero z)
        rw [show D*0^4=0 by simp] at t
        omega
      simp [g] at h
    omega
  rw [Nat.add_comm x,Nat.add_comm a]
  exact larger b0 (Nat.le_of_not_ge h) t

theorem by_heavy {D T Y Z a : Nat} (hd : 0<D) (u : D≤T^4)
    (p : T*Y ≤ D*Z) (h : D*Z^2 ≤ a^2) : Y^4 ≤ D*a^4 := by
  have t := Nat.pow_le_pow_left p 4
  rw [Nat.mul_pow,Nat.mul_pow D] at t
  have e := Nat.mul_le_mul_right (Y^4) u
  have f := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left h 2)
  apply Nat.le_of_mul_le_mul_left _ hd
  grind

end Ternary.Whistlingduck
