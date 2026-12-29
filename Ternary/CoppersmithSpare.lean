import Ternary.CoppersmithRow

/-! Pay two unmarked ends on a nonempty window out of one degree-five surplus unit. -/
namespace Ternary.Coppersmith
open Lower Chart
set_option maxHeartbeats 4220000
set_option maxRecDepth 4226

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

noncomputable def fee (L : List (Box d)) (x : Window d) :=
  duos L (exposedFee L x)

theorem exact_transfer (h : Double L) :
    6*4^d≤3*(2^d*L.length)+census 1 1 (fee L) := by
  have t := routing h (openRow L)
  have f (b) (u : b∈L) (c) (v : c∈L) :
      Skatebird.price (openRow L) b c = census 1 1 (fun x => exposedFee L x b c) := by
    unfold Skatebird.price
    rw [←census_sumI]
    exact congrArg (census 1 1) (funext fun x => total_fee u v x)
  rw [Sittella.pairs_eq f,←allPairs (exposedFee L)] at t
  exact t

def spare (L : List (Box d)) (x : Window d) :=
  if Active.count L x=0 then 0 else 2*duos L (lit x) - Active.count L x

theorem spare_le (h : Double L) (x : Window d) :
    spare L x≤2*(DawnCut.boundary L x+4*DawnCut.refund L x+
      Flowerpiercer.surplus L x) := by
  have a := Quartz.even (Browncreeper.of_double h).balanced x
  unfold spare Flowerpiercer.surplus
  split <;> omega

theorem spare_budget (h : Double L) :
    18*4^d+census 1 1 (spare L) ≤ 2*(2^d*(2*CometInd.edges L+4*L.length)) := by
  have t := census_mono 1 1 (spare_le h)
  simp only [census_mul,census_add] at t
  have w := Flowerpiercer.global_bound h
  unfold DawnCut.excess DawnCut.pairsSaved at w
  omega

end Ternary.Coppersmith
