import Ternary.StarlingPresent

/-! An occupied rectangle excludes the other family throughout its plane. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The first of two lists cannot meet any other entry of their union. -/
def Apart (L : List (Box 6)) (s t j : I) (F G : Weight) :=
  ∀ u v w, 0<cell L s t j u v w F →
    cell L s t j u v w F+cell L s t j u v w G≤1

variable {F G : Weight}

theorem rotate (n : Apart L s t j F G) : Apart L t j s F G := by
  intro v w u
  rw [← cell_rot L s t j,← cell_rot L s t j]
  exact n u v w

theorem occupied_cut (n : Apart L s t j F G)
    (f : ∀ x∈L, F x≠0 → bit x t=1 ∧ bit x j=1)
    (g : ∀ x∈L, G x≠0 → bit x t=1 ∧ bit x j=1)
    (p : 0<cutFee L s u F) : cutFee L s u G=0 := by
  obtain ⟨x,px,fx⟩ := obtain_point p
  change 0<ht x s u*F x at fx
  rcases hit_cases x s u with i|i
  · simp [i] at fx
  rw [i,Nat.one_mul] at fx
  obtain ⟨tx,jx⟩ := f x px (Nat.ne_of_gt fx)
  by_cases q : 0<cutFee L s u G
  · obtain ⟨y,py,gy⟩ := obtain_point q
    change 0<ht y s u*G y at gy
    rcases hit_cases y s u with i'|i'
    · simp [i'] at gy
    rw [i',Nat.one_mul] at gy
    obtain ⟨ty,jy⟩ := g y py (Nat.ne_of_gt gy)
    obtain ⟨v,xv,yv⟩ := Kestrel.intersect x y tx ty
    obtain ⟨w,xw,yw⟩ := Kestrel.intersect x y jx jy
    have y₁ := term_cell px i xv xw F
    have y₂ := term_cell py i' yv yw G
    have := n u v w (by omega)
    omega
  omega

theorem per_cut (n : Apart L s t j F G)
    (f : ∀ x∈L, F x≠0 → bit x t=1 ∧ bit x j=1) (u : Letter) :
    cutFee L s u F≤1 := by
  have p (k y : Letter) : cell L s t j u k y F≤1 := by
    by_cases z : 0<cell L s t j u k y F
    · have := n u k y z; omega
    omega
  have q (k : Letter) : strip L s t u k F≤1 := by
    have y := sum_bound (g:=fun _ => 1) (p k)
    rw [twice_strip (fun x px fx => (f x px fx).2)] at y
    simp only [sum3] at y
    omega
  have y := sum_bound (g:=fun _ => 1) q
  rw [twice_cut (fun x px fx => (f x px fx).1)] at y
  simp only [sum3] at y
  omega

end Ternary.Starling
