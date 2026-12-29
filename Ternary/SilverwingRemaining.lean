import Ternary.SilverwingEqual

/-! Measure the parity of split directions not used at earlier tests. -/
namespace Ternary.Silverwing
open Lower Chart
set_option maxHeartbeats 4290000
set_option maxRecDepth 4296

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
def fresh (I : List (Fin d)) (b : Box d) (A : List (Box d)) (x : Window d) (j : Fin d) :=
  if j∈I then 0 else localBit A b x j

def score (I : List (Fin d)) (b : Box d) (A : List (Box d)) (x : Window d) :=
  sumI (fresh I b A x)

def clipped (I : List (Fin d)) (b : Box d) (A : List (Box d)) (x : Window d) :=
  score I b A x+Waterthrush.bit b A x-marks b A x

def billOf (I : List (Fin d)) (b : Box d) (A : List (Box d)) :=
  census 1 1 (clipped I b A)

def FullSplit (b : Box d) (A : List (Box d)) (i : Fin d) :=
  ∀ c∈A, live b c → splits i b c=1

theorem at_split (f : FullSplit b A i) (x : Window d) :
    localBit A b x i=Waterthrush.bit b A x := by
  unfold localBit sideSum Waterthrush.bit marks
  congr 1
  apply Sittella.sum_eq
  intro c v
  by_cases z : live b c
  · rw [f c v z,Nat.one_mul]
  simp [vanished z]

theorem merge_score (w : L.Perm (A++B)) (x : Window d) (b : Box d) (I : List (Fin d)) :
    score I b L x ≤ score I b A x+score I b B x := by
  unfold score
  rw [←sumI_add]
  apply sumI_mono
  intro j
  unfold fresh localBit sideSum
  rw [split_sum w]
  split <;> omega

end Ternary.Silverwing
