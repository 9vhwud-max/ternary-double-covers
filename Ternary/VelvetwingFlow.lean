import Ternary.VelvetwingParity

/-! The total outgoing flow of a class with a nonzero mark parity has a uniform floor. -/
namespace Ternary.Velvetwing
open Lower Chart
set_option maxHeartbeats 4380000
set_option maxRecDepth 4386

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
noncomputable def flux (L : List (Box d)) (a : Box d) :=
  total L (fun b => memberOf a b*runoff L b)

theorem one_charge (a b c : Box d) :
    census 1 1 (fun x => localFlux a x b c)=memberOf a b*spill b c := by
  by_cases v : key b=key c
  · simp [localFlux,spill,v,census_const]
  simp only [localFlux,spill,v,ite_false,census_mul,memberOf,headcount]

theorem visible (h : CometCore.Twice L) (a : Box d) :
    massOdd (CometInd.charge (memberOf a) L) ≤ flux L a := by
  have t := census_mono 1 1 (flow_at h a)
  rw [census_total 1 1 L (fun x b => total L (localFlux a x b))] at t
  have z (b) : census 1 1 (fun x => total L (localFlux a x b))=memberOf a b*runoff L b := by
    rw [census_total 1 1 L (fun x c => localFlux a x b c)]
    simp only [one_charge,total_scale,runoff]
  simp only [z] at t
  exact t

theorem floor (h : CometCore.Twice L) (w : CometInd.charge (memberOf a) L x%2=1) :
    2^d≤flux L a := Nat.le_trans (minimal (class_linear _ _) w) (visible h _)

end Ternary.Velvetwing
