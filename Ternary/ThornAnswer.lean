import Ternary.ThornAcross
import Ternary.ThornPool
import Ternary.ThornWidth63
import Ternary.ThornWidth64
import Ternary.ThornWidth65
import Ternary.ThornWidth66
import Ternary.ThornWidth67
import Ternary.ThornWidth68

/-! Combine the six verified searches with the common rank, cap and row hypotheses. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {f : Mat} {p q r : Part} {y z : Band}

theorem Mat.total_width (e : f.ranks.sum=41) :
    f.slot.n + f.ju.tot + f.rSum = 205+f.ranks.K := by
  simp only [Slot.n,Mat.slot,Mat.ranks,Counts.sum,Counts.K,Mat.ju,Mat.jv,Band.tot,
    Band.plus,Col.plus,Col.tot,Mat.rSum,Col.inc] at *
  omega

theorem Shared.bottom (t : Shared f p q r) : 3*f.slot.base ≤ f.rSum := by
  have := t.rows0.left; have := t.rows1.left; have := t.rows2.left
  rw [t.width]; omega

theorem Pivot.floor (t : Pivot f y z) : 63 ≤ f.slot.n := by
  have a := t.fy.floor; have b := t.fz.floor
  rw [grade_tot] at a b
  rw [Mat.n_eq t.mass,t.sum,band_plus,band_plus]
  change 63 ≤ 21+y.tot+z.tot
  omega

theorem clean_width {n : Nat} (a : 63 ≤ n) (b : n ≤ 68) : Clean (openings n) := by
  rcases (show n=63 ∨ n=64 ∨ n=65 ∨ n=66 ∨ n=67 ∨ n=68 by omega)
    with h|h|h|h|h|h <;> rw [h]
  · exact width63
  · exact width64
  · exact width65
  · exact width66
  · exact width67
  · exact width68

theorem conclude (a : Pivot f y z) (b : Across f) (t : Shared f p q r)
    (e : eligible f.ranks=true) (v : f.ranks.vol=486) : f=wished := by
  have k : f.ranks.K ≤ 127 := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1.1.1.1.1.1
  have hb := t.bottom
  have hj := b.lo
  have hw := Mat.total_width a.mass
  unfold Slot.base at hb hj
  have u := a.included e v (by unfold startRank; omega)
  have h := clean_width a.floor (by omega) _ u
  by_cases he : f=wished
  · exact he
  have w : counter f.slot=true := List.any_eq_true.mpr
    ⟨f,a.built b,by simp only [bad,t.compat,decide_eq_true he,Bool.and_self]⟩
  exact False.elim (by rw [h] at w; contradiction)

end Ternary.Thorn
