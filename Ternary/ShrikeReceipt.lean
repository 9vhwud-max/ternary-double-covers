import Ternary.ShrikeRecovery
import Ternary.ShrikeDense

/-! Balance both charges against the local quadratic allowance. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt collect spend factor)
theorem receipt (l : Nat) (h : Double L) (hb : b ∈ units L c) :
    3375*l*quota L c + rateCharge L b c + 882144*goodN L c + 760320*net L b c +
      103680*collect L c b + 6652800*pairs b*l ≤
      main l (pairs b) + 1296000*(goodN L c)^2 + 103680*spend L c b := by
  have h1 := pair_allowance L c b hb
  have hr : 3*net L b c ≤ 2*(pairs b-count L c)^2 :=
    Nat.le_trans (bills h c b hb).2 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 2))
  by_cases hn : (units L c).length=2
  · have hz : excluded L c b=0 := by
      simp only [excluded,ex,hn,ite_true,Nat.mul_zero,sumI_zero]
    have hc : net L b c = 0 := by
      have := (bills h c b hb).2
      rw [hz] at this
      omega
    rw [count_sum] at h1
    have ht := low l (pairs b) (goodN L c) (wide L c) _ _ (by omega) (split_total L c)
    simp only [quota,rateCharge,Drake.collect,spend,Drake.factor,hn,ite_true,hc,
      count_sum,Nat.mul_zero,Nat.add_zero]
    grind
  have hg : goodN L c=0 := by
    have he (i : Fin d) : good L c i=0 := by
      have := good_bit L c i
      by_cases hi : good L c i=1
      · exact (hn (Square.good_shape (Square.good_prod h c i hi)).1).elim
      omega
    rw [goodN,funext he,sumI_zero]
  have hu : wide L c=count L c := by have := count_sum L c; omega
  have hf : free L c=0 := by have := split_total L c; omega
  by_cases he : (units L c).length=4
  · simpa [quota,rateCharge,Drake.collect,spend,Drake.factor,hn,he,hg,hu,hf] using
      middle l (pairs b) (count L c) _ (by omega) hr
  · simpa [quota,rateCharge,Drake.collect,spend,Drake.factor,hn,he,hg,hu,hf] using
      large l (pairs b) (count L c) _ (by omega) hr

end Ternary.Shrike
