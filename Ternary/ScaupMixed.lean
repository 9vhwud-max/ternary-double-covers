import Ternary.ScaupAccount

/-! An endpoint imbalance identity for mixed edges. -/
namespace Ternary.Scaup
open Lower Chart
set_option maxHeartbeats 3850000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Tuftedduck
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def ends (b c : Box d) := headcount b c + headcount c b
def uneven (b c : Box d) := ends b c-2*joined b c

theorem ends_eq (b c : Box d) : ends b c=2*joined b c+uneven b c := by
  have t := paired b c
  have s := paired c b
  rw [←reverse_join b c] at s
  unfold uneven ends
  omega

theorem endsTotal (h : Double L) : duos L ends=2^d*L.length := by
  have r := accounting (Sandgrouse.partial_of_full h) (fun _ => 1)
  unfold contribution at r
  unfold ends
  simpa only [Nat.one_mul,total_const] using r

theorem joinTotal (L : List (Box d)) : duos L joined=DawnCut.isolated L := by
  rw [DawnCut.isolated,allPairs]
  rfl

theorem unevenTotal (h : Double L) :
    duos L uneven=DawnCut.excess L+2*DawnCut.pairsSaved L := by
  have a : duos L ends=2*duos L joined+duos L uneven := by
    clear h
    induction L with
    | nil => rfl
    | cons b L ih =>
      have t := congrArg (total L) (funext (ends_eq b))
      rw [total_plus,total_scale] at t
      rw [duos,duos,duos]
      omega
  rw [endsTotal h,joinTotal] at a
  have := DawnCut.marksTotal h
  omega

end Ternary.Scaup
