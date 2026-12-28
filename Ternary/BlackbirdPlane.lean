import Ternary.BlackbirdLines

/-! A single minimum plane with its two J coordinates has a unique hole. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


/-- One minimum plane suffices; no block of three doubled axes is needed. -/
theorem saturation (h : Double L) (d : Slot L true s t j u) (v w : Letter) :
    count L s t j 0 u v w + 2*count L s t j 1 u v w = 6 := by
  obtain ⟨a,b,c,e⟩ : ∃ a b c, Six s t j a b c := by
    obtain ⟨a,b,c,f⟩ := d
    exact ⟨c,a,b,J_order f.sep⟩
  let F := fun v w => count L s t j 0 u v w + 2*count L s t j 1 u v w
  have p (v w : Letter) : 6 ≤ F v w := by
    have := (volume3 h e u v w).1
    unfold F; rcases J_together h d v w with y|y <;> omega
  have q : Kestrel.surface (fun _ _ => 6)=Kestrel.surface F := by
    obtain ⟨m,n,_⟩ := J_planes d
    have r : Kestrel.surface F =
        Kestrel.surface (count L s t j 0 u) + 2*Kestrel.surface (count L s t j 1 u) := by
      simp only [Kestrel.surface,F,Kestrel.sum_mul,Kestrel.sum_plus]
    rw [r,m,n]; rfl
  have y (i) : sum3 (fun _ => 6) ≤ sum3 (F i) := sum_bound (p i)
  exact (sum_eq_cap (p v) (sum_eq_cap y q v) w).symm

theorem alternative (h : Double L) (d : Slot L true s t j u) (v w : Letter) :
    count L s t j 0 u v w+6*weak L s t j u v w=6 ∧
    count L s t j 1 u v w=3*weak L s t j u v w ∧
    count L s t j 2 u v w=4*weak L s t j u v w := by
  have r := saturation h d v w
  rcases J_together h d v w with ⟨a,b⟩|⟨a,b⟩ <;>
    simp [weak,Kestrel.mark,a,b] at r ⊢ <;> omega

theorem one_hole (h : Double L) (d : Slot L true s t j u) :
    Kestrel.surface (weak L s t j u)=1 := by
  have k : count L s t j 1 u = fun v w => 3*weak L s t j u v w :=
    funext (fun v => funext (fun w => (alternative h d v w).2.1))
  have y := (J_planes d).2.1
  rw [k] at y
  simp only [Kestrel.surface,Kestrel.sum_mul] at y ⊢
  omega

end Ternary.Blackbird
