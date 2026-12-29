import Ternary.SaltatorAll

/-! Separate the directed entropy price from the shared-pair charge. -/
namespace Ternary.Turnstone
open Lower Chart
set_option maxHeartbeats 3880000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def entropy (b c : Box d) :=
  depth b c*headcount b c + depth c b*headcount c b
def penalty (b c : Box d) := common b c*uneven b c

theorem decompose (b c : Box d) :
    contribution pairs b c = entropy b c + penalty b c + 4*N2 b c := by
  have t := ends_eq b c
  unfold ends at t
  have a := depth_sum b c
  have u := depth_sum c b
  rw [symmetric c b] at u
  have z := refund_eq b c
  unfold contribution entropy penalty
  grind

theorem identity_sum (L : List (Box d)) :
    duos L (contribution pairs) =
      duos L entropy+duos L penalty+4*duos L N2 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have u := congrArg (total L) (funext (decompose b))
    rw [total_plus,total_plus,total_scale] at u
    rw [duos,duos,duos,duos]
    omega

end Ternary.Turnstone
