import Ternary.KilldeerLines

/-! A counting bound for three coincident holes. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A triple coincidence requires eighteen cores: two parents
jointly visible on the parallel planes must meet the same cell. -/
theorem need_eighteen (h : Double L) (d : Slot L true s t j u)
    (q : Slot L true s t j r) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (k : weak L s t j u v w=1)
    (a : weak L s t j r l z=1) (p : v≠l) (m : w≠z) :
    18≤total L (core s t j) := by
  obtain ⟨i,vi,li⟩ := third_letter v l
  obtain ⟨o,wo,zo⟩ := third_letter w z
  have y : cutFee L s u (rk s t j 0)+cutFee L s r (rk s t j 0) ≤
      total L (core s t j)+count L s t j 0 u i o := by
    unfold cutFee Kestrel.count Kestrel.cell
    rw [← total_plus,← total_plus]
    apply total_le
    intro x x₀
    change ht x s u * rk s t j 0 x + ht x s r * rk s t j 0 x ≤
      core s t j x + ht x s u * (ht x t i * (ht x j o * rk s t j 0 x))
    by_cases b : back s t j x=0
    · have z₀ : rk s t j 0 x=1 := by simp [rk,Kestrel.mark,b]
      rcases hit_cases x s u with e|e
      · rcases hit_cases x s r with n|n
        · simp [e,n]
        obtain ⟨b₁,b₂⟩ := (J_shape q x₀ n).1 b
        have := exact_corner h q a x₀ n b
        have := missing_one b₁ p
        have := missing_one b₂ m
        have w := core_meets q f g x₀ n b (by omega)
        simp [e,n,z₀,w]
      have w := core_meets d f g x₀ e b (by have := exact_corner h d k x₀ e b; omega)
      rcases hit_cases x s r with n|n
      · simp [e,n,z₀,w]
      obtain ⟨b₁,b₂⟩ := both_lines h d q k a p m vi li wo zo x₀ e n b
      simp [e,n,z₀,w,b₁,b₂]
    simp [rk,Kestrel.mark,b]
  have := (alternative h d i o).1
  rw [(J_numbers d).2.2.2,(J_numbers q).2.2.2] at y
  omega

theorem at_hole (h : Double L) (d : Slot L true s t j u) :
    ∃ l z, weak L s t j u l z=1 := by
  apply Classical.byContradiction
  intro p
  have n : weak L s t j u = fun _ _ => 0 := by
    funext l z
    have e := (alternative h d l z).1
    have k : weak L s t j u l z ≠ 1 := fun y => p ⟨l,z,y⟩
    omega
  have y := one_hole h d
  rw [n] at y
  contradiction

end Ternary.Killdeer
