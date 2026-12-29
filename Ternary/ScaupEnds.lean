import Ternary.TuftedduckScore

/-! Incidences distinguished by which end is marked. -/
namespace Ternary.Scaup
open Lower Chart
set_option maxHeartbeats 3850000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Tuftedduck
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def endMark (x : Window d) (b c : Box d) := oddHit x b * lit x b c

def headcount (b c : Box d) := census 1 1 (fun x => endMark x b c)

def joined (b c : Box d) := census 1 1 (fun x => DawnCut.bright x b c)

def contribution (f : Box d → Nat) (b c : Box d) :=
  f b * headcount b c + f c * headcount c b

theorem end_degree (h : CometCore.Twice L) (x : Window d) (m : b∈L) :
    total L (endMark x b)=2*oddHit x b := by
  unfold endMark
  rw [total_scale]
  have e : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases e with u|u
  · simp [u]
  rw [Sandgrouse.marked h b m u,Nat.mul_comm]

theorem on_self (x : Window d) (b : Box d) : endMark x b b=oddHit x b := by
  rw [endMark,lit,loop]
  change oddHit x b*oddHit x b=oddHit x b
  have e : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases e with u|u <;> simp [u]

theorem paired (b c : Box d) : joined b c≤headcount b c := by
  apply census_mono
  intro x
  unfold DawnCut.bright endMark
  split
  · rename_i h
    simp [h.1]
  omega

theorem reverse_join (b c : Box d) : joined b c=joined c b := by
  unfold joined
  apply congrArg
  funext x
  rw [DawnCut.bright,DawnCut.bright,litSwap]
  simp only [and_comm]

end Ternary.Scaup
