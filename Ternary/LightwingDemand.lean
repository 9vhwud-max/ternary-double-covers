import Ternary.LightwingRoute

/-! A first weighted moment of the source degrees. -/
namespace Ternary.Lightwing
open Lower Chart
set_option maxHeartbeats 5950000
set_option maxRecDepth 5956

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

noncomputable def sourcePrice (L : List (Box d)) (r : Nat) (v : Window d) :=
  sumI (fun k => linePrice L r k v * tick L v k) * degree L v

noncomputable def demand (L : List (Box d)) (r : Nat) :=
  Brant.tally (sourcePrice L r)

theorem at_source (h : Double L) (hd : 1≤d) (q r : Nat) (v : Window d) :
    q*sourcePrice L r v ≤ q*routed L q r v +
      (q*d+(r+2)*d)*sumI (fun i => rowLoss L i v) := by
  have t := sumI_mono (fun i => sumI_mono (pair_claim h hd q r v i))
  simp only [sumI_add,sumI_mul,axis_mul] at t
  have u := Nat.mul_le_mul_right (sumI (fun i => rowLoss L i v)) (line_budget hd L r v)
  unfold routed sourcePrice degree rowLoss
  unfold rowLoss at t u
  grind

theorem demand_bound (h : Double L) (hd : 1≤d) (q r : Nat) :
    q*demand L r ≤ q*arrivals L q r + (q*d+(r+2)*d)*scratches L := by
  have t := census_mono 1 1 (at_source h hd q r)
  simp only [census_add,census_mul] at t
  exact Nat.le_trans t (Nat.add_le_add (Nat.mul_le_mul_left q (route_bound L q r)) (Nat.le_refl _))

end Ternary.Lightwing
