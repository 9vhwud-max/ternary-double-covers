import Ternary.DrakeDense

/-! Pay all charges at one box occurrence and one marked window. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem one_receipt (l : Nat) (h : Double L) (c : Window d)
    (b : Box d) (hb : b ∈ units L c) :
    29*(45*l*quota L c +
      64*(180*(pairs b * goodN L c) + 168*goodN L c + 100*(excluded L c b)^2) +
      1440*collect L c b) + 1440*(276*pairs b*l) ≤
    1440*mainCost l (pairs b) +
      29*(64*(290*(goodN L c)^2)+1440*spend L c b) := by
  have h1 := pair_allowance L c b hb
  by_cases hn : (units L c).length=2
  · have hz : excluded L c b=0 := by
      simp only [excluded,ex,hn,ite_true,Nat.mul_zero,sumI_zero]
    rw [count_sum] at h1
    simp only [quota,collect,spend,factor,hn,ite_true,hz,count_sum]
    exact two_marks _ _ _ _ (by omega)
  have hg : goodN L c=0 := by
    have he (i : Fin d) : good L c i=0 := by
      have := good_bit L c i
      by_cases hi : good L c i=1
      · exact (hn (Square.good_shape (Square.good_prod h c i hi)).1).elim
      omega
    rw [goodN,funext he,sumI_zero]
  have hu : wide L c=count L c := by have := count_sum L c; omega
  by_cases he : (units L c).length=4
  · simpa [quota,collect,spend,factor,he,hg,hu] using four_marks l _ _ _ h1
  · simpa [quota,collect,spend,factor,hn,he,hg,hu] using many_marks l _ _ _ h1

end Ternary.Drake
