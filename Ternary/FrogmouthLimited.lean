import Ternary.TurnstoneCost

/-! Bound the entropy penalty only on edges with endpoint imbalance. -/
namespace Ternary.Frogmouth
open Lower Chart
set_option maxHeartbeats 3890000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator Turnstone
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def Limited (L : List (Box d)) (k : Nat) :=
  ∀ b∈L, ∀ c∈L, uneven b c≠0 → common b c≤k

theorem always (L : List (Box d)) : Limited L d := by
  intro b _ c _ _
  have := depth_sum b c
  have := pairs_le b
  omega

theorem sum_limit {k : Nat} (a : Limited L k) :
    duos L penalty≤k*duos L uneven := by
  rw [← scale]
  apply Pinkfoot.duo_le
  intro b u c v
  by_cases t : uneven b c=0
  · simp [penalty,t]
  exact Nat.mul_le_mul_right _ (a b u c v t)

theorem weighted_depth {k : Nat} (h : Double L) (a : Limited L k) :
    12*4^d≤2^d*(8*L.length+CometInd.edges L)+
      2*k*(DawnCut.excess L+2*DawnCut.pairsSaved L) := by
  have t := sum_limit a
  rw [unevenTotal h] at t
  rw [Nat.mul_assoc 2 k]
  have v := charges h
  omega

end Ternary.Frogmouth
