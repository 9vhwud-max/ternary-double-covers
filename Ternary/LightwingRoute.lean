import Ternary.LightwingPickup

/-! Source tariffs and the single-letter route. -/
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

theorem claim_cost (L : List (Box d)) (q r : Nat) (i k : Fin d) :
    Brant.tally (claimAt L q r i k) ≤
        sum3 (fun a => Brant.tally (fun z => offer L q r a z i k)) := by
  unfold claimAt
  simp only [sum3,tally_add]
  exact Nat.add_le_add (Nat.add_le_add (pickup_cost ..) (pickup_cost ..)) (pickup_cost ..)

noncomputable def routed (L : List (Box d)) (q r : Nat) (v : Window d) :=
  sumI (fun i => sumI (fun k => claimAt L q r i k v))

theorem route_bound (L : List (Box d)) (q r : Nat) :
    Brant.tally (routed L q r) ≤ arrivals L q r := by
  have t := sumI_mono (fun i => sumI_mono (claim_cost L q r i))
  simp only [sum3,sumI_add] at t
  unfold routed arrivals received incoming column
  simp only [sum3,tally_axes]
  exact t

theorem pair_claim (h : Double L) (hd : 1≤d) (q r : Nat) (v : Window d) (i k : Fin d) :
    q*((linePrice L r k v * tick L v k)*tick L v i) ≤
      q*claimAt L q r i k v + q*d*blemish L i k v +
        linePrice L r k v * rowLoss L i v := by
  by_cases hi : tick L v i=1
  case neg =>
    have := tick_le L v i
    simp [show tick L v i=0 by omega]
  by_cases hk : tick L v k=1
  case neg =>
    have := tick_le L v k
    simp [show tick L v k=0 by omega]
  rw [hi,hk,Nat.mul_one,Nat.mul_one]
  by_cases g : rowLoss L i v ≤ q
  case neg =>
    rw [Nat.mul_comm q (linePrice ..)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge g)) (Nat.le_add_left ..)
  by_cases e : blemish L i k v=0
  · obtain ⟨ne,f⟩ := sound_pair h hi hk e
    obtain ⟨z,p⟩ := make_ray h ne f hi hk
    have := Nat.mul_le_mul_left q (claim_ray p g r)
    omega
  have b := Nat.mul_le_mul_left (q*d) (Nat.one_le_iff_ne_zero.mpr e)
  have t := Nat.mul_le_mul_left q (per_line hd L r k v)
  rw [Nat.mul_one] at b
  omega

end Ternary.Lightwing
