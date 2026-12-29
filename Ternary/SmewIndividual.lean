import Ternary.SmewThreshold

/-! The scaled local remainder is bounded by the entropy and actual excess pairs. -/
namespace Ternary.Smew
open Lower Chart
set_option maxHeartbeats 4340000
set_option maxRecDepth 4346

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
def remainder (k : Nat) (b : Box d) (A : List (Box d)) (x : Window d) :=
  2*polarity A b x+k*Waterthrush.bit b A x-k*marks b A x

def budget (k : Nat) (b : Box d) (A : List (Box d)) :=
  census 1 1 (remainder k b A)

theorem one_row (h : Double L) (w : L.Perm (b::A)) (k : Nat) (x : Window d) :
    remainder k b A x ≤ 2*total A (fun c => Saltator.depth b c*endMark x b c) +
      2*duos A (extra k b x) := by
  by_cases z : Waterthrush.bit b A x=0
  · have t := even_case z k
    rw [remainder,z,Nat.mul_zero]
    omega
  have u : Waterthrush.bit b A x=1 := by unfold Waterthrush.bit at *;omega
  have v := bit_single (Silverwing.root h w) u
  have s := (rest h w x).symm.trans u
  rw [remainder,u,v]
  simp only [endMark,s,Nat.one_mul,Nat.mul_one]
  have := split_sum_all A b x
  omega

theorem individual (h : Double L) (w : L.Perm (b::A)) (k : Nat) :
    budget k b A ≤ 2*localEntropy b A + 2*cross k b A := by
  have t := census_mono 1 1 (one_row h w k)
  rw [census_add,census_mul,census_mul,census_total 1 1 A
    (fun x c => Saltator.depth b c*endMark x b c),allPairs (extra k b)] at t
  simp only [extra,census_mul] at t
  exact t

end Ternary.Smew
