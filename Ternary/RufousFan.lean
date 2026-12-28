import Ternary.RufousTriple

/-! A fan of three incoming arrows exceeds the price at a neighbour. -/
namespace Ternary.Rufous
open Lower Chart
set_option maxHeartbeats 2760000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem triangle_cost (h : Board B p) (r : Arrow B j i) (s : Arrow B k i)
    (t : Arrow B l i) (a : j≠k) (b : j≠l) (c : k≠l) :
    6≤p [(k,none),(j,none)] := by
  have v := valid_more (valid_one j none) (free_one a.symm none) none
  have w := free_more (free_one b.symm none) c.symm none
  have lower (u : Cut) : 3≤p [(l,u),(k,none),(j,none)] := by
    have z := triple h r s t a b c u
    have y := free_more (free_more (free_one (arrow_ne r).symm none)
      (arrow_ne s).symm none) (arrow_ne t).symm u
    exact Nat.le_trans (Rosella.spread (tri_var z)) (sees h.toLedger (valid_more v w u) y)
  have he := h.split v w
  have big := four_mono lower
  rw [he] at big
  change 12≤2*p _ at big
  omega

theorem crossing (h : Board B p) (r : Arrow B j i) (s : Arrow B k i)
    (t : Arrow B l i) (a : j≠k) (b : j≠l) (c : k≠l) (u : Cut) :
    2≤p [(k,u),(j,none)] := by
  obtain ⟨x,hx,_⟩ := triple h r t s b a c.symm u 0
  apply h.active (valid_more (valid_one j none) (free_one a.symm none) u)
  refine ⟨x,hx.1,?_⟩
  intro e m
  apply hx.2
  simp at m ⊢;grind

theorem no_three (h : Board B p) (r : Arrow B j i) (s : Arrow B k i)
    (t : Arrow B l i) (a : j≠k) (b : j≠l) (c : k≠l) : False := by
  have y := triangle_cost h r s t a b c
  have x := crossing h r s t a b c
  have e := h.split (valid_one j none) (free_one a.symm none)
  simp only [Greylag.four] at e
  have := x (some 0)
  have := x (some 1)
  have := x (some 2)
  have := h.cap j
  omega

theorem indegree (h : Board B p) (r : Arrow B j i) (s : Arrow B k i)
    (t : Arrow B l i) (a : j≠k) : l=j ∨ l=k := by
  by_cases b : l=j
  · exact .inl b
  by_cases c : l=k
  · exact .inr c
  exact (no_three h r s t a (Ne.symm b) (Ne.symm c)).elim

end Ternary.Rufous
