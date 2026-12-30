import Ternary.ScreamerArrivals

/-! Charge depth failures at the last resampled coordinate. -/
namespace Ternary.Goosefinch
open Lower Chart
set_option maxHeartbeats 5940000
set_option maxRecDepth 5946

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

noncomputable def flood (L : List (Box d)) (q r : Nat) : Charge d :=
  fun i k l z => linePrice L r l z * test (q < depth L z i k l)

/-- A fourth direction is integrated before the weighted resampling estimate is used. -/
theorem flood_term (L : List (Box d)) (q r : Nat) (i k l : Fin d) :
    q*total3D (flood L q r) i k l ≤
      sumI (fun j => Brant.tally (fun x => linePrice L r l x*shower L i j k l x)) := by
  unfold total3D
  rw [←tally_mul,←tally_axes (fun z j => linePrice L r l z*shower L i j k l z)]
  apply census_mono
  intro z
  rw [flood,sumI_mul,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  change q*test (q < depth L z i k l) ≤ depth L z i k l
  by_cases g : q < depth L z i k l
  · rw [yes g,Nat.mul_one]; exact Nat.le_of_lt g
  rw [no g,Nat.mul_zero]; exact Nat.zero_le _

theorem flood_bound (hd : 1≤d) (L : List (Box d)) (q r : Nat) :
    q*triples (total3D (flood L q r)) ≤ 256*(r+2)*d^4*haze L := by
  have t := wet_quad hd L r
  rw [last_row] at t
  rw [←triple_mul]
  exact Nat.le_trans (triple_mono (flood_term L q r)) t

theorem accounting (L : List (Box d)) (q r : Nat) :
    Screamer.cost L q r = d^2*triples (total3D (plusDiag L)) +
                     d*triples (total3D (flood L q r)) := by
  unfold Screamer.cost Screamer.failure penalties defect
  simp only [tally_axes,tally_add,tally_mul,sumI_add,sumI_mul]
  rfl

theorem penalty_bound (h : Double L) (hd : 1≤d) (q r : Nat) :
    q*Screamer.cost L q r ≤ 13*q*d^4*mass L + 256*(r+2)*d^5*haze L := by
  rw [accounting]
  have t := Nat.mul_le_mul_left (q*d^2) (plus_sum h)
  have u := Nat.mul_le_mul_left d (flood_bound hd L q r)
  grind

end Ternary.Goosefinch
