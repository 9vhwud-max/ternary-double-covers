import Ternary.SmewGroup

/-! Trade spare ends for an arbitrary cutoff; retain the exact excess cost. -/
namespace Ternary.Snowfinch
open Lower Chart
set_option maxHeartbeats 4350000
set_option maxRecDepth 4356

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
open Smew
theorem billed (k : Nat) (L : List (Box d)) (x : Window d) :
    2*Silverbill.row L x ≤ total L (fun b => balance k L b x)+k*spare L x := by
  unfold Silverbill.row spare
  split
  · omega
  have v (b : Box d) : 2*polarity L b x+k*(2*oddHit x b) ≤
      balance k L b x+k*total L (lit x b) := by unfold balance;omega
  have t := total_le L _ _ (fun b _ => v b)
  simp only [total_plus,total_scale,endpoints] at t
  change 2*total L (fun b => polarity L b x)+k*(2*Active.count L x) ≤
    total L (fun b => balance k L b x)+k*(Active.count L x+2*duos L (lit x)) at t
  rw [Nat.mul_add,Nat.mul_left_comm k 2 (Active.count L x)] at t
  rw [Nat.mul_sub]
  omega

theorem combined (h : Double L) (k : Nat) :
    12*4^d≤6*(2^d*L.length)+2*duos L Turnstone.entropy+
      2*pairLoad k L+k*census 1 1 (spare L) := by
  have u := parity_bound h
  have s := Smew.group h k
  have t := census_mono 1 1 (billed k L)
  rw [census_mul,census_add,census_total 1 1 L (fun x b => balance k L b x),census_mul] at t
  change _ ≤ total L (localBill k L)+k*census 1 1 (spare L) at t
  omega

theorem weighted (h : Double L) (k : Nat) :
    (12+18*k)*4^d ≤ 2^d*((8+8*k)*L.length+(1+4*k)*CometInd.edges L)+2*pairLoad k L := by
  have s := combined h k
  have u := Nat.mul_le_mul_left k (spare_budget h)
  have w := tangent_sum h
  grind

end Ternary.Snowfinch
