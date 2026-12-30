import Ternary.ScreamerTangent

/-! Sum at a marked site and then over source letters. -/
namespace Ternary.Screamer
open Lower Chart
set_option maxHeartbeats 5930000
set_option maxRecDepth 5936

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

noncomputable def incoming (L : List (Box d)) (q r : Nat) (a : Ink) (z : Window d) :=
  sumI (column L q r a z)

noncomputable def failure (L : List (Box d)) (q r : Nat) (z : Window d) :=
  sumI (penalties L q r z)

theorem window_budget (h : Double L) (hd : 1≤d) (q r s : Nat) (a : Ink) (z : Window d) :
    216*s^2*incoming L q r a z ≤
      (108*d*s^3+96*q*((r+2)*d)^3)*countAt L z + 162*s*failure L q r z := by
  by_cases e : 2 ≤ countAt L z
  · have t := sumI_mono (single h q r s a z)
    simp only [sumI_add,sumI_mul,axes_const] at t
    have u := Nat.mul_le_mul_left (108*d*s^3+96*q*((r+2)*d)^3) e
    have p := kept_sum h hd q r a z
    unfold incoming failure
    grind
  have g (i : Fin d) : column L q r a z i=0 :=
    Nat.eq_zero_of_not_pos (fun p => e (presence h p))
  simp only [incoming,funext g,sumI_zero,Nat.mul_zero,Nat.zero_le]

noncomputable def cost (L : List (Box d)) (q r : Nat) := Brant.tally (failure L q r)

noncomputable def received (L : List (Box d)) (q r : Nat) (a : Ink) :=
  Brant.tally (incoming L q r a)

noncomputable def arrivals (L : List (Box d)) (q r : Nat) := sum3 (received L q r)

theorem letter_budget (h : Double L) (hd : 1≤d) (q r s : Nat) (a : Ink) :
    216*s^2*received L q r a ≤
      (108*d*s^3+96*q*((r+2)*d)^3)*mass L + 162*s*cost L q r := by
  have t := census_mono 1 1 (window_budget h hd q r s a)
  simp only [census_add,census_mul] at t
  exact t

theorem arrival_bound (h : Double L) (hd : 1≤d) (q r s : Nat) :
    216*s^2*arrivals L q r ≤
      3*(108*d*s^3+96*q*((r+2)*d)^3)*mass L + 486*s*cost L q r := by
  have t := letter_budget h hd q r s 0
  have u := letter_budget h hd q r s 1
  have v := letter_budget h hd q r s 2
  unfold arrivals sum3
  grind

end Ternary.Screamer
