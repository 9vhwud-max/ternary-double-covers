import Ternary.KestrelJPin

/-! Simultaneous pinning on the two transverse axes and saturation modulo eight. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem J_together (h : Double L) (d : Slot L true s t j u) (v w : Letter) :
    (count L s t j 1 u v w=0 ∧ count L s t j 2 u v w=0) ∨
    (count L s t j 1 u v w=3 ∧ count L s t j 2 u v w=4) := by
  have r := J_pin h d.swap w
  rw [← live_swap s t j] at r
  rcases J_pin h d v with q|q
  · have y : cell L s t j u v w (live s t j)=0 := by
      apply Sora.vanish
      intro x p
      rcases hit_cases x s u with i|i
      · simp [i]
      by_cases z : live s t j x=0
      · simp [z]
      simp [J_zero _ _ _ _ _ p i z q]
    unfold live at y
    rw [cell_add] at y
    unfold count; left; omega
  rcases r with n|n
  · have y : cell L s t j u v w (live s t j)=0 := by
      apply Sora.vanish
      intro x p
      rcases hit_cases x s u with i|i
      · simp [i]
      by_cases z : live s t j x=0
      · simp [z]
      have zv := z
      rw [live_swap] at zv n
      simp [J_zero _ _ _ _ _ p i zv n]
    unfold live at y
    rw [cell_add] at y
    unfold count; left; omega
  have m (k : Nat) (b : k=1 ∨ k=2) :
      count L s t j k u v w=cutFee L s u (rk s t j k) := by
    unfold count cell cutFee
    apply Sora.same; intro x p
    rcases hit_cases x s u with i|i
    · unfold ht at i; simp [ht,i]
    by_cases z : live s t j x=0
    · unfold live at z
      have wk : rk s t j k x=0 := by rcases b with rfl|rfl <;> omega
      simp [wk]
    have f := J_all d p i z q
    rw [live_swap] at z n
    have g := J_all d.swap p i z n
    simp only [f,g,Nat.one_mul]; rfl
  exact Or.inr ⟨(m 1 (.inl rfl)).trans (J_numbers d).1,
    (m 2 (.inr rfl)).trans (J_numbers d).2.1⟩

theorem J_planes (d : Slot L true s t j u) :
    surface (count L s t j 0 u)=48 ∧ surface (count L s t j 1 u)=3 ∧
    surface (count L s t j 2 u)=4 := by
  have formula (r : Nat) (q : r≤2) :
      surface (count L s t j r u) =
        (if r=0 then 4 else 1) * cutFee L s u (rk s t j r) := by
    unfold count; rw [plane_cell]
    unfold cutFee
    rw [← total_scale]
    apply Sora.same; intro x p
    rcases hit_cases x s u with i|i
    · unfold ht at i; simp [i]
    have y := J_shape d p i
    by_cases w : back s t j x=r
    · rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
      · obtain ⟨a,b⟩ := y.1 w
        unfold ht at i
        simp [i,a,b] <;> omega
      · obtain ⟨a,b⟩ := y.2 (.inl w)
        simp [a,b]
      · obtain ⟨a,b⟩ := y.2 (.inr w)
        simp [a,b]
    simp [rk,mark,w]
  obtain ⟨x,y,_,w⟩ := J_numbers d
  rw [formula 0 (by decide),formula 1 (by decide),formula 2 (by decide),x,y,w]
  decide

theorem J_saturate (h : Block L o true s t j) (e : u≠o s) (v w : Letter) :
    count L s t j 0 u v w + 2*count L s t j 1 u v w = 6 := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have d := h.fst u e
  let F := fun v w => count L s t j 0 u v w + 2*count L s t j 1 u v w
  have p (v w : Letter) : 6 ≤ F v w := by
    have := (volume3 h.cov z u v w).1
    unfold F; rcases J_together h.cov d v w with y|y <;> omega
  have q : surface (fun _ _ => 6)=surface F := by
    obtain ⟨m,n,_⟩ := J_planes d
    have r : surface F = surface (count L s t j 0 u) + 2*surface (count L s t j 1 u) := by
      simp only [surface,F,sum_mul,sum_plus]
    rw [r,m,n]; rfl
  have y (i) : sum3 (fun _ => 6) ≤ sum3 (F i) := sum_bound (p i)
  exact (sum_eq_cap (p v) (sum_eq_cap y q v) w).symm

end Ternary.Kestrel
