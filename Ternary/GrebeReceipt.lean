import Ternary.GrebeDense
import Ternary.DrakeBound

/-! The payment per incidence, still multiplied by its number of pair sides. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
/-- Integer form of the local estimate, scaled by 384 times the rank.
Summation over the marks of a *fixed* box will cancel that rank. -/
theorem receipt (l : Nat) (h : Double L) (hb : b ∈ units L c) :
    pairs b*(117*(3*l*quota L c +
      96*(8*(pairs b*goodN L c)+8*goodN L c+8*net L b c) +
      88*collect L c b) + 384*(344*pairs b*l)) ≤
    pairs b*(384*main l (pairs b) +
      117*(96*(13*(goodN L c)^2)+88*spend L c b)) + 117*192*power L b c := by
  have h1 := pair_allowance L c b hb
  by_cases hn : (units L c).length=2
  · have hz : excluded L c b=0 := by
      simp only [excluded,ex,hn,ite_true,Nat.mul_zero,sumI_zero]
    have hc : net L b c = 0 := by
      have := (bills h c b hb).2
      rw [hz] at this
      omega
    rw [count_sum] at h1
    simp only [quota,Drake.collect,spend,Drake.factor,hn,ite_true,hc,count_sum,Nat.mul_zero,Nat.add_zero]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (low l (pairs b) (goodN L c) (wide L c) (by omega))) (Nat.le_add_right _ _)
  have hg : goodN L c=0 := by
    have he (i : Fin d) : good L c i=0 := by
      have := good_bit L c i
      by_cases hi : good L c i=1
      · exact (hn (Square.good_shape (Square.good_prod h c i hi)).1).elim
      omega
    rw [goodN,funext he,sumI_zero]
  have hu : wide L c=count L c := by have := count_sum L c; omega
  have hr := reserve h hb (y:=pairs b-count L c) (by omega) (by omega)
  by_cases he : (units L c).length=4
  · simpa [quota,Drake.collect,spend,Drake.factor,hn,he,hg,hu] using
      middle l (pairs b) (count L c) _ _ (by omega) hr
  · simpa [quota,Drake.collect,spend,Drake.factor,hn,he,hg,hu] using
      large l (pairs b) (count L c) _ _ (by omega) hr

end Ternary.Grebe
