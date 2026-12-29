import Ternary.SwamphenDegree

/-! One fair binary digit for each directed split. -/
namespace Ternary.Striatedfinch
open Lower Chart
set_option maxHeartbeats 4250000
set_option maxRecDepth 4256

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
open Broadwing
/-- Sum of a test function over all subsets by cardinality. -/
def cube : Nat → (Nat → Nat) → Nat
  | 0,g => g 0
  | q+1,g => cube q g+cube q (fun n => g (1+n))

def step (s t : Side) (u : Cut) := if u=none then 0 else Stoneturner.drop s t

def coeff (s t : Side) (n : Nat) (u : Cut) :=
  if step s t u=n then weight s t u%2 else 0

def test (g : Nat → Nat) (x : Window d) (b c : Box d) :=
  g (exposed x b c)*lit x b c

theorem digits (s t : Side) :
    (Stoneturner.drop s t=0 ∨ Stoneturner.drop s t=1) ∧
    quad (coeff s t 0)=quad (first s t) ∧
    quad (coeff s t 1)=Stoneturner.drop s t*quad (first s t) := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem extend_test (s t : Side) (u : Cut) (g : Nat → Nat)
    (x : Window d) (b c : Box d) :
    test (d:=d+1) g (u,x) (s,b) (t,c)=
      coeff s t 0 u*test g x b c+coeff s t 1 u*test (fun n => g (1+n)) x b c := by
  have z : lit (d:=d+1) (u,x) (s,b) (t,c)=weight s t u%2*lit x b c := by
    unfold lit
    rw [Forktail.row,Nat.mul_mod]
    rcases (show weight s t u%2=0 ∨ weight s t u%2=1 by omega) with w|w <;>
      rw [w] <;> simp
  have w : step s t u=0 ∨ step s t u=1 := by
    unfold step
    split
    · exact Or.inl rfl
    exact (digits s t).1
  unfold test
  rw [z,Coppersmith.next]
  change g (step s t u+exposed x b c)*_ = _
  rcases w with w|w <;> simp only [coeff,w,ite_true,ite_false,Nat.zero_ne_one,
    Nat.one_ne_zero,Nat.zero_add,Nat.zero_mul,Nat.add_zero] <;> ac_rfl

end Ternary.Striatedfinch
