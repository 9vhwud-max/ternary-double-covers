import Ternary.ReedwarblerCongestion

/-! A marking edge spends a split at a star for every unmarked end. -/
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

/-- Only splits at letters can carry a signal from this child. -/
def showSplit (i : Fin d) (x : Window d) (b c : Box d) :=
  if axis x i=none then 0 else splits i b c

def exposed (x : Window d) (b c : Box d) :=
  sumI fun i => showSplit i x b c

theorem side_cost (a : On s t u) :
    (if u=none then 0 else Stoneturner.drop s t)+(1-overlap u s%2) =
      Stoneturner.drop s t := by
  revert a
  cases s <;> cases t <;> rename_i i j <;> cases u with
  | none => revert i j;decide +kernel
  | some l => revert i j l;decide +kernel

theorem next (s t : Side) (u : Cut) (x : Window d) (b c : Box d) :
    exposed (d:=d+1) (u,x) (s,b) (t,c)=
      (if u=none then 0 else Stoneturner.drop s t)+exposed x b c := rfl

theorem one_lost (m : Mark b c x) :
    exposed x b c+(1-oddHit x b)≤depth b c := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    obtain ⟨f,g⟩ := (Forktail.mark s t b c u x).mp m
    have r := ih g
    have v := side_cost f
    rw [next,Saltator.depth]
    change _+(1-overlap u s*vol x b%2)≤_
    rw [Nat.mul_mod]
    unfold oddHit at r
    have w : overlap u s%2=0 ∨ overlap u s%2=1 := by omega
    rcases w with w|w <;> rw [w] <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.mod_mod] <;> omega

end Ternary.Coppersmith
