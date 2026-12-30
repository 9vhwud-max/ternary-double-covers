import Ternary.CapercaillieTotal

/-! A two-regime bound for the cubic inequality. -/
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

/-- The cubic tangent and a high-end quadratic tangent agree on the needed bound.
    No division by the number of offers is used. -/
theorem tangent {n C D : Nat} (p : n^3 ≤ C+3*n*D) (s : Nat) :
    108*s^2*n ≤ 108*s^3 + 16*C + 81*s*D := by
  by_cases e : 16*n ≤ 27*s
  · have g := Nat.mul_le_mul_left (4*(n+3*s)) (sq_amgm (2*n) (3*s))
    have u := Nat.mul_le_mul_left 16 p
    have t := Nat.mul_le_mul_right (3*D) e
    grind
  have hn : 0<n := by omega
  have g := Nat.mul_le_mul_left (27*s*n) (sq_amgm n (2*s))
  have u := Nat.mul_le_mul_left (27*s) p
  have t := Nat.mul_le_mul_right C (Nat.le_of_not_ge e)
  apply Nat.le_of_mul_le_mul_left _ hn
  grind

theorem single (h : Double L) (q r s : Nat) (a : Ink) (z : Window d) (i : Fin d) :
    108*s^2*column L q r a z i ≤
        108*s^3 + 16*triples (kept L q r a z i) + 81*s*penalties L q r z i :=
  tangent (moment h q r a z i) s

end Ternary.Screamer
