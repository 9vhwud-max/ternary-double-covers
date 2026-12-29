import Ternary.OwlfinchResidual

/-! Exact charges on marked ends and a three-box correction on unmarked ends. -/
namespace Ternary.Seagull
open Lower Chart
set_option maxHeartbeats 4320000
set_option maxRecDepth 4326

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
def entropyAt (b c : Box d) := Saltator.depth b c*headcount b c

def localEntropy (b : Box d) (A : List (Box d)) := total A (entropyAt b)

def triple (I : List (Fin d)) (b c a : Box d) :=
  census 1 1 (fun x => Owlfinch.toll I b x c a)

theorem split_sum_all (A : List (Box d)) (b : Box d) (x : Window d) :
    polarity A b x ≤ total A (fun c => Saltator.depth b c*lit x b c) := by
  have t := sumI_mono (fun i : Fin d =>
    show localBit A b x i≤sideSum A b x i by unfold localBit;omega)
  unfold sideSum at t
  rw [sumI_swap] at t
  simp only [Crestedlark.multiply,resolution] at t
  exact t

theorem single_row (h : Double L) (w : L.Perm (b::A)) (x : Window d) :
    net b A x ≤ total A (fun c => Saltator.depth b c*endMark x b c) +
      duos A (Owlfinch.toll [] b x) := by
  by_cases z : Waterthrush.bit b A x=0
  · have t := unmarked z []
    have m : clipped [] b A x=net b A x := by
      have e : fresh [] b A x=fun i => localBit A b x i := by funext i;simp [fresh]
      rw [clipped,Silverwing.score,e,net,polarity]
    rw [m] at t
    omega
  have u : Waterthrush.bit b A x=1 := by unfold Waterthrush.bit at *;omega
  have v := bit_single (Silverwing.root h w) u
  have s := (rest h w x).symm.trans u
  rw [net,u,v]
  simp only [endMark,s,Nat.one_mul]
  have := split_sum_all A b x
  omega

theorem local_cost (h : Double L) (w : L.Perm (b::A)) :
    costOf b A ≤ localEntropy b A + duos A (triple [] b) := by
  have t := census_mono 1 1 (single_row h w)
  rw [census_add,census_total 1 1 A (fun x c => Saltator.depth b c*endMark x b c),
    allPairs (fun x => Owlfinch.toll [] b x)] at t
  simp only [census_mul] at t
  exact t

end Ternary.Seagull
