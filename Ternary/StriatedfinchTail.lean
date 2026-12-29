import Ternary.StriatedfinchDistribution

/-! Remove the all-letter term to obtain the exact overflow on unmarked ends. -/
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
theorem first_step (s t : Side) (u : Cut) (v : first s t u=1) :
    step s t u=Stoneturner.drop s t := by
  revert v
  cases s <;> cases t <;> rename_i i j <;> cases u with
  | none => revert i j;decide +kernel
  | some l => revert i j l;decide +kernel

theorem top (w : endMark x b c=1) : exposed x b c=Saltator.depth b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    rw [(Stoneturner.line s t u b c x).1] at w
    have e : first s t u=1 := by
      by_cases r : first s t u=1
      · exact r
      have z : first s t u=0 := by unfold Stoneturner.first at *;split <;> simp_all
      rw [z,Nat.zero_mul] at w
      contradiction
    rw [e,Nat.one_mul] at w
    have f := w
    rw [Coppersmith.next,ih f,Saltator.depth]
    exact congrArg (·+Saltator.depth b c) (first_step s t u e)

def tail (r k : Nat) :=
  cube r (fun n => if n=r then 0 else n-k)

theorem spill_eq (b c : Box d) (k : Nat) :
    spill k b c=headcount b c*tail (Saltator.depth b c) k := by
  unfold spill tail
  rw [←distribution]
  apply congrArg
  funext x
  by_cases e : lit x b c=0
  · simp [over,test,e]
  have w : lit x b c=1 := by unfold lit at *;omega
  have t : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases t with t|t
  · have := one_lost (x:=x) (b:=b) (c:=c) w
    have r : exposed x b c≠Saltator.depth b c := by omega
    simp [over,test,t,r]
  have r := top (x:=x) (b:=b) (c:=c) (by simp [endMark,t,w])
  simp [over,test,t,r]

end Ternary.Striatedfinch
