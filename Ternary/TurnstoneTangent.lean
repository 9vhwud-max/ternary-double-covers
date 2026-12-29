import Ternary.TurnstoneScore

/-! An integer tangent estimate at depths two and three. -/
namespace Ternary.Turnstone
open Lower Chart
set_option maxHeartbeats 3880000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem tangent (r : Nat) : 4*r ≤ 4+2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    by_cases h : r<2
    · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide
    have t : 2^2 ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem end_rate (b c : Box d) :
    4*(depth b c*headcount b c)≤4*headcount b c+2^d*adj b c := by
  have u := Nat.mul_le_mul_right (headcount b c) (tangent (depth b c))
  rw [Nat.add_mul,Nat.mul_assoc,incident_eq] at u
  exact u

theorem reverse_adj (b c : Box d) : adj b c=adj c b := by
  have r : live b c ↔ live c b := by simp only [live,inter,Nat.mul_comm]
  simp [adj,r]

theorem rate (b c : Box d) :
    4*entropy b c≤4*ends b c+2*(2^d*adj b c) := by
  have u := end_rate b c
  have v := end_rate c b
  rw [reverse_adj c b] at v
  unfold entropy ends
  omega

end Ternary.Turnstone
