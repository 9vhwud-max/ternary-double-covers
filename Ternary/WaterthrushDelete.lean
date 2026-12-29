import Ternary.WaterthrushFixed

/-! Write this price on the actual neighbor list by deleting the occurrence itself. -/
namespace Ternary.Waterthrush
open Lower Chart
set_option maxHeartbeats 4280000
set_option maxRecDepth 4286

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
def marks (b : Box d) (A : List (Box d)) (x : Window d) := total A (lit x b)

def bit (b : Box d) (A : List (Box d)) (x : Window d) := marks b A x%2

def net (b : Box d) (A : List (Box d)) (x : Window d) :=
  polarity A b x+bit b A x-marks b A x

def costOf (b : Box d) (A : List (Box d)) := census 1 1 (net b A)

theorem remove_self (p : L.Perm (b::A)) (x : Window d) :
    polarity L b x=polarity A b x := by
  unfold polarity
  apply congrArg
  funext i
  rw [localBit,sideSum,total_perm p,total_cons]
  have z : splits i b b=0 := by simp [splits,Stoneturner.drop,samePair]
  rw [z,Nat.zero_mul,Nat.zero_add]
  rfl

theorem rest (h : Double L) (p : L.Perm (b::A)) (x : Window d) :
    bit b A x=oddHit x b := by
  have t := rowParity h b x
  rw [total_perm p,total_cons,lit,loop] at t
  change (oddHit x b+marks b A x)%2=0 at t
  have z : oddHit x b≤1 := by unfold oddHit;omega
  unfold bit
  omega

theorem price_eq (h : Double L) (p : L.Perm (b::A)) :
    fixedFee L b=costOf b A := by
  unfold fixedFee costOf
  apply congrArg
  funext x
  rw [due,remove_self p,total_perm p,total_cons,net,rest h p]
  have z : lit x b b=oddHit x b := by rw [lit,loop];rfl
  rw [z,marks]
  omega

end Ternary.Waterthrush
