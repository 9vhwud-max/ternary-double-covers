import Ternary.BlackbirdSolid

/-! Each rear letter at a solid fibre receives two points. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


theorem four_area (h : Double L) (y : Solid L s t j u v w)
    (e : Six s t j a b c) (l : Letter) :
    slotSum L s t j u v w a l (rk s t j 0)+4*slotSum L s t j u v w a l (rk s t j 3)=18 := by
  obtain ⟨st,sj,sa,_,_,tj,ta,_,_,ja,_⟩ := (show Six s t j a b c from e)
  rw [← view4 h st sj tj sa ta ja u v w l]
  unfold slotSum
  rw [← cell_scale,← cell_add]
  apply Kestrel.cell_eq
  intro x p i k m
  obtain ⟨a₀,a₃⟩ := mark_axis e x
  rcases y.ranks e p i k m with q|q
  · simp [rk,Kestrel.mark,q,a₀ q]
  · simp [rk,Kestrel.mark,q,a₃ q] <;> omega

theorem two_points (h : Double L) (y : Solid L s t j u v w)
    (e : Six s t j a b c) (l : Letter) :
    slotSum L s t j u v w a l (rk s t j 0)=2 := by
  have p (i : Letter) : 2≤slotSum L s t j u v w a i (rk s t j 0) := by
    have := four_area h y e i; omega
  have r : sum3 (fun i => slotSum L s t j u v w a i (rk s t j 0))=6 := by
    rw [slices]
    refine Eq.trans ?_ y.six
    apply Kestrel.cell_eq
    intro x _ _ _ _
    obtain ⟨a₀,_⟩ := mark_axis e x
    by_cases n : back s t j x=0
    · simp [a₀ n]
    simp [rk,Kestrel.mark,n]
  exact (sum_eq_cap p (Eq.trans (show sum3 (fun _ => 2)=6 from rfl) r.symm) l).symm

end Ternary.Blackbird
