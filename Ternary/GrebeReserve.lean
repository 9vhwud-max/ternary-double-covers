import Ternary.GrebeRise
import Ternary.GrebeTest

/-! A degree-square reserve from the reverse graph. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
theorem degree_budget (h : Double L) (b : Box d) (c : Window d) (y : Nat) :
    12*y*net L b c ≤ 9*power L b c + 4*y^2*excluded L c b := by
  unfold net power ps excluded
  simp only [← sumI_mul,← sumI_add]
  apply sumI_mono
  intro i
  rw [sumI_mul]
  by_cases hz : sumI (link L b c i) = 0
  · rw [hz,Nat.mul_zero]; exact Nat.zero_le _
  obtain ⟨p,e,g,z,m⟩ := link_slot h b c i (by omega)
  have hp : isPair (axis b i) = 1 := p
  simp only [rise,p,e,g,z,hp,Nat.mul_one,Nat.one_mul,Nat.sub_zero]
  have := Nat.pow_le_pow_left m 2
  have := Flag.square (3*sumI (link L b c i)) (2*y)
  grind

/-- The tangent is evaluated at the unused capacity, not at the full rank. -/
theorem reserve (h : Double L) (hb : b ∈ units L c) {y : Nat}
    (lo : excluded L c b ≤ y) (hi : y ≤ pairs b) :
    72*pairs b*net L b c + 8*y^3 ≤
      48*pairs b*y^2 + 18*power L b c := by
  have he := degree_budget h b c y
  have ht := Nat.le_trans (bills h c b hb).2
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left lo 2))
  have hm := Nat.mul_le_mul_left (4*y^2) lo
  have hr := Nat.mul_le_mul_left (24*pairs b-8*y) ht
  have ha := Nat.sub_add_cancel (show 8*y ≤ 24*pairs b by omega)
  have := congrArg (· * net L b c) ha
  have := congrArg (· * y^2) ha
  grind

end Ternary.Grebe
