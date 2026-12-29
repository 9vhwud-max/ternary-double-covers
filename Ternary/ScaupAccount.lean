import Ternary.ScaupEnds

/-! Transfer an arbitrary vertex weight to marked edges. -/
namespace Ternary.Scaup
open Lower Chart
set_option maxHeartbeats 3850000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Tuftedduck
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem at_window (h : CometCore.Twice L) (x : Window d) (f : Box d → Nat) :
    duos L (fun b c => f b*endMark x b c+f c*endMark x c b) =
      total L (fun b => f b*oddHit x b) := by
  have r := aggregate L (fun b c => f b*endMark x b c)
  simp only [on_self,total_scale] at r
  have e (b) (m : b∈L) : f b*total L (endMark x b)=2*(f b*oddHit x b) := by
    rw [end_degree h x m,Nat.mul_left_comm]
  have a : total L (fun b => f b*total L (endMark x b)) =
      total L (fun b => 2*(f b*oddHit x b)) :=
    Nat.le_antisymm (total_le _ _ _ (fun b m => Nat.le_of_eq (e b m)))
      (total_le _ _ _ (fun b m => Nat.le_of_eq (e b m).symm))
  rw [total_scale] at a
  omega

theorem accounting (h : CometCore.Twice L) (f : Box d → Nat) :
    duos L (contribution f)=2^d*total L f := by
  have r := congrArg (census 1 1) (funext fun x => at_window h x f)
  rw [allPairs (fun x b c => f b*endMark x b c+f c*endMark x c b),
      census_total 1 1 L (fun x b => f b*oddHit x b)] at r
  simp only [census_add,census_mul,odd_count] at r
  rw [← total_scale]
  unfold contribution headcount
  simpa only [Nat.mul_comm (2^d)] using r

end Ternary.Scaup
