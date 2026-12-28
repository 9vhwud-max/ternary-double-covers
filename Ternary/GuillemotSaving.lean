import Ternary.GuillemotSmall

/-! Four distinct holes reduce the maximum core size from eighteen to fifteen. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem site_empty (h : Double L) (d : Slot L true s t j u)
    (k : weak L s t j u v w=1) (a : I) (l : Letter) :
    cell L s t j u v w (stripe s t j a l) = 0 := by
  have z : cell L s t j u v w (stripe s t j a l) ≤ count L s t j 0 u v w := by
    apply cell_le
    intro x _ _ _ _
    rcases hit_cases x a l with q|q <;> simp [Kestrel.stripe,core,q,heavy,Kestrel.mark] <;>
      split <;> simp
  have := (alternative h d v w).1
  omega

theorem stripe_saving (h : Double L) (d : Band L s t j α) (f : Band L t j s β)
    (n : total L (small s t j)≤6) (e : Six s t j a b c) (l : Letter) :
    total L (stripe s t j a l) ≤ 5 := by
  obtain ⟨v,nv⟩ := any_other β
  obtain ⟨r,z,k⟩ := shared_core h d (f v nv) e l
  let N : Net := fun u v w => if u=α then 0 else weak L s t j u v w
  let M : Net := fun u v w => if v=β then 0 else weak L s t j u v w
  let Y := cells L s t j (stripe s t j a l)
  have g (u v w : Letter) : Y u v w+2*N u v w+2*M u v w ≤ 2 := by
    have x := common_cap h e k u v w
    unfold Y cells N M
    by_cases q : weak L s t j u v w=0
    · simp [q,x]
    have y : weak L s t j u v w=1 := by
      unfold Kestrel.weak Kestrel.mark at q ⊢
      by_cases g' : Kestrel.count L s t j 1 u v w=3 <;> simp [g'] at q ⊢
    by_cases i : u=α
    · by_cases m : v=β
      · simp only [ite_eq_left i,ite_eq_left m]; omega
      have b := weak_rot L s t j u v w
      have t' := site_empty h (f v m) (b.symm.trans y) a l
      have eq : cell L s t j u v w (stripe s t j a l)=0 := by
        unfold Kestrel.stripe
        rw [core_rot s t j,cell_rot L s t j]
        exact t'
      simp only [ite_eq_left i,ite_eq_right m,y,eq]; decide
    have j' := site_empty h (d u i) y a l
    by_cases m : v=β
    · simp only [ite_eq_left m,ite_eq_right i,y,j']; decide
    have := seven_small h (d u i) (f v m) y
    omega
  have z₀ : cube Y=8*total L (stripe s t j a l) := stripe_eight L s t j a l
  have z₁ : cube N=2 := holes h d
  have z₂ : cube M=2 := by
    unfold M
    simp only [weak_rot L s t j]
    exact (cube_rot (fun v w u => if v=β then 0 else weak L t j s v w u)).trans (holes h f)
  have y := cube_le g
  rw [cube_const,cube_add,cube_add,cube_mul,cube_mul,z₀,z₁,z₂] at y
  omega

theorem four_holes (h : Double L) (d : Band L s t j α) (f : Band L t j s β)
    (n : total L (small s t j)≤6) (e : Six s t j a b c) :
    total L (core s t j)≤15 := by
  rw [split_core e]
  exact sum_bound (g:=fun _ => 5) (stripe_saving h d f n e)

end Ternary.Guillemot
