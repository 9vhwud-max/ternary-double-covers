import Ternary.BlackbirdArea

/-! Line parity forces both of these points into the same second letter. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


def strand (s t j a b : I) (l r : Letter) (n : Nat) (x : Box 6) :=
  ht x a l * (ht x b r * rk s t j n x)

theorem two_line (h : Double L) (y : Solid L s t j u v w)
    (e : Six s t j a b c) (l r : Letter) :
    cell L s t j u v w (strand s t j a b l r 0) +
      2*cell L s t j u v w (strand s t j a b l r 3) = 6 := by
  rw [← line_exact h e u v w l r,← cell_scale,← cell_add]
  apply Kestrel.cell_eq
  intro x p i k m
  obtain ⟨c₀,c₃⟩ := mark_axis (rearSix e) x
  rcases y.ranks e p i k m with q|q
  · simp [strand,rk,Kestrel.mark,q,c₀ q]
  simp [strand,rk,Kestrel.mark,q,c₃ q,Nat.mul_comm,Nat.mul_left_comm]

theorem below_strand (L : List (Box 6)) (s t j a b : I) (u v w l r : Letter) :
    cell L s t j u v w (strand s t j a b l r 0) ≤
      slotSum L s t j u v w a l (rk s t j 0) := by
  apply cell_le
  intro x _ _ _ _
  rcases hit_cases x b r with n|n <;> simp [strand,n]

theorem strand_target (h : Double L) (y : Solid L s t j u v w)
    (e : Six s t j a b c) {x : Box 6} (p : x∈L)
    (i : ht x s u=1) (k : ht x t v=1) (m : ht x j w=1)
    (n : back s t j x=0) (q : ht x a l=1) (f : ht x b r=1) :
    cell L s t j u v w (strand s t j a b l r 0) =
      slotSum L s t j u v w a l (rk s t j 0) := by
  have g := term_cell p i k m (strand s t j a b l r 0)
  have d : strand s t j a b l r 0 x=1 := by simp [strand,q,f,rk,Kestrel.mark,n]
  rw [d] at g
  have := two_points h y e l
  have := below_strand L s t j a b u v w l r
  have := two_line h y e l r
  omega

end Ternary.Blackbird
