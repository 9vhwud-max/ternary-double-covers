import Ternary.MangotreeGlobal

/-! Shared-edge cuts form a submodular physical network. -/
namespace Ternary.Crestedlark
open Lower Chart
set_option maxHeartbeats 4190000
set_option maxRecDepth 4196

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

/-- The first argument is the receiver. -/
def supply (b c : Box d) := headcount c b-joined b c
noncomputable def passage (b c : Box d) := capacity b c+joined b c-ends b c

theorem union_bound (b c : Box d) : ends b c≤capacity b c+joined b c := by
  unfold ends headcount joined
  rw [←all_hits,←census_add,←census_add]
  apply census_mono
  intro x
  have u : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have v : oddHit x c=0 ∨ oddHit x c=1 := by unfold oddHit;omega
  unfold endMark
  rw [litSwap x c b]
  rcases u with u|u <;> rcases v with v|v <;> simp [DawnCut.bright,u,v]

theorem incoming (b c : Box d) : supply b c+supply c b=uneven b c := by
  have e := ends_eq b c
  unfold ends at e
  have := paired b c
  have h := paired c b
  rw [←reverse_join b c] at h
  unfold supply
  rw [←reverse_join b c]
  omega

theorem network (b c : Box d) (p q : Bool) :
    leak b c p q=(if p then 0 else supply b c)+(if q then 0 else supply c b)+
      (if p=q then 0 else passage b c) := by
  have e := union_bound b c
  have z := paired b c
  have y := paired c b
  rw [←reverse_join b c] at y
  cases p <;> cases q <;> simp [leak,←incoming]
  all_goals
    unfold ends at e
    simp only [supply,passage,ends,←reverse_join b c]
    omega

theorem submodular (b c : Box d) :
    leak b c false false + leak b c true true + 2*passage b c =
      leak b c false true + leak b c true false := by
  simp only [network,ite_false,ite_true,Bool.false_eq_true,
    reduceCtorEq]
  omega

end Ternary.Crestedlark
