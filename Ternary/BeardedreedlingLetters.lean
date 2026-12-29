import Ternary.SeagullMixture

/-! One-coordinate tests for a common mark on two distinct cells. -/
namespace Ternary.Beardedreedling
open Lower Chart
set_option maxHeartbeats 4330000
set_option maxRecDepth 4336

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
def change (s t l : Side) :=
  if Stoneturner.drop s t=Stoneturner.drop s l then 0 else 1

def miss (s t l : Side) := if Meet s t l then 0 else 1

def clash : {n : Nat} → Box n → Box n → Box n → Nat
  | 0,_,_,_ => 0
  | _+1,(s,b),(t,c),(l,a) => miss s t l+clash b c a

def firstWeight (s t l : Side) (u : Cut) :=
  (weight s t u%2)*(weight s l u%2)

theorem table (s t l : Side) (p : Hits s t) (q : Hits s l) :
    2^(change s t l+miss s t l)*quad (firstWeight s t l)=2 := by
  revert p q
  cases s <;> cases t <;> cases l <;> rename_i i j k <;> revert i j k <;> decide +kernel

theorem lit_first (s t : Side) (u : Cut) (x : Window d) (b c : Box d) :
    lit (d:=d+1) (u,x) (s,b) (t,c)=weight s t u%2*lit x b c := by
  unfold lit
  rw [Forktail.row,Nat.mul_mod]
  rcases (show weight s t u%2=0 ∨ weight s t u%2=1 by omega) with w|w <;> rw [w] <;> simp

theorem prefixed (s t l : Side) (u : Cut) (x : Window d) (b c a : Box d) :
    Owlfinch.together (d:=d+1) (u,x) (s,b) (t,c) (l,a) =
      firstWeight s t l u*Owlfinch.together x b c a := by
  unfold Owlfinch.together firstWeight
  rw [lit_first,lit_first]
  ac_rfl

theorem nextD (s t l : Side) (b c a : Box d) :
    distance (d:=d+1) [] (s,b) (t,c) (l,a)=change s t l+distance [] b c a := rfl

end Ternary.Beardedreedling
