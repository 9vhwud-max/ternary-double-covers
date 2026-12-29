import Ternary.FrogmouthLimited

/-! Eliminate the residual count between the two independent estimates. -/
namespace Ternary.Frogmouth
open Lower Chart
set_option maxHeartbeats 3890000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator Turnstone
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem eliminate {k : Nat} (h : Double L) (a : Limited L k) :
    (36+30*k)*4^d+24*k*DawnCut.pairsSaved L≤
      2^d*((24+12*k)*L.length+(3+8*k)*CometInd.edges L) := by
  have t := weighted_depth h a
  have r := Nat.mul_le_mul_left (2*k) (Sabrewing.uniform h)
  grind

theorem degree {k : Nat} (h : Double L) (a : Limited L k)
    (u : (3+8*k)*CometInd.edges L≤(12+18*k)*L.length) : 2^d≤L.length := by
  have t := eliminate h a
  have s := Nat.mul_le_mul_left (2^d) u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<36+30*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem eight (h : Double L) (a : Limited L 0)
    (u : CometInd.edges L≤4*L.length) : 2^d≤L.length :=
  degree h a (by omega)

end Ternary.Frogmouth
