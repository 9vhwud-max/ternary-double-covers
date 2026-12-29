import Ternary.BroadwingTest

/-! Eliminate unmarked ends using the reserve of the degree-five inequality. -/
namespace Ternary.Broadwing
open Lower Chart
set_option maxHeartbeats 4230000
set_option maxRecDepth 4236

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
open Coppersmith
def spill (k : Nat) (b c : Box d) :=
  census 1 1 (fun x => over k x b c)

def overflow (L : List (Box d)) (k : Nat) :=
  duos L (fun b c => spill k b c+spill k c b)

theorem capped (h : Double L) (k : Nat) :
    6*4^d≤3*(2^d*L.length)+duos L entropy+overflow L k+k*census 1 1 (spare L) := by
  have t := census_mono 1 1 (row h k)
  simp only [census_add,census_mul,allPairs,incidence] at t
  have s := exact_transfer h
  unfold overflow spill entropy headcount
  omega

theorem limit (h : Double L) (k : Nat) :
    (12+36*k)*4^d≤
      2^d*((8+16*k)*L.length+(1+8*k)*CometInd.edges L)+2*overflow L k := by
  have t := capped h k
  have u := tangent_sum h
  have v := Nat.mul_le_mul_left (2*k) (spare_budget h)
  grind

theorem criterion (h : Double L) (k : Nat)
    (u : 2^d*((1+8*k)*CometInd.edges L)+2*overflow L k≤2^d*((4+20*k)*L.length)) :
    2^d≤L.length := by
  have t := limit h k
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<12+36*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind

end Ternary.Broadwing
