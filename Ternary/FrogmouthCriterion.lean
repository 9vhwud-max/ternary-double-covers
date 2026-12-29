import Ternary.FrogmouthMasks

/-! The unrestricted and side-dependent degree criteria. -/
namespace Ternary.Frogmouth
open Lower Chart
set_option maxHeartbeats 3890000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator Turnstone
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem real_mixed (p : uneven b c≠0) : live b c ∧ MixedAxis b c := by
  constructor
  · apply Classical.byContradiction
    intro n
    have r : ¬live c b := by simpa only [live,inter,Nat.mul_comm] using n
    simp [uneven,ends,null_end n,null_end r] at p
  apply Classical.byContradiction
  intro n
  have r : ¬MixedAxis c b := fun u => n (flip_mixed u)
  rw [uneven,ends,homogeneous n,homogeneous r,reverse_join c b] at p
  omega

theorem limit_of_sides {k : Nat}
    (p : ∀ b∈L, ∀ c∈L, live b c → MixedAxis b c → common b c≤k) : Limited L k :=
  fun b u c v e => p b u c v (real_mixed e).1 (real_mixed e).2

theorem unconditional (h : Double L) :
    (36+30*(d-1))*4^d+24*(d-1)*DawnCut.pairsSaved L≤
      2^d*((24+12*(d-1))*L.length+(3+8*(d-1))*CometInd.edges L) := by
  apply eliminate h
  exact limit_of_sides fun b _ c _ _ p => by have := mixed_common p;omega

theorem all_dimensions (h : Double L)
    (u : (3+8*(d-1))*CometInd.edges L≤(12+18*(d-1))*L.length) : 2^d≤L.length :=
  degree h (limit_of_sides fun _ _ _ _ _ p => by have := mixed_common p;omega) u

theorem threshold (h : Double L)
    (p : ∀ b∈L, ∀ c∈L, live b c → MixedAxis b c → common b c=0)
    (u : CometInd.edges L≤4*L.length) : 2^d≤L.length :=
  eight h (limit_of_sides fun b f c g e t => Nat.le_of_eq (p b f c g e t)) u

end Ternary.Frogmouth
