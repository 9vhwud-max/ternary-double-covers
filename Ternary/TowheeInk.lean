import Ternary.TinamouMinima

/-! Colouring the six-pair entries by two omissions. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The full-pair occurrences of a specified colour. -/
def ink (a b : I) (l r : Letter) :=
  shade b r (shade a l (fun x => if pairs x=6 then 1 else 0))

theorem ink_data {x : Box 6} (g : ink a b l r x≠0) :
    ink a b l r x=1 ∧ pairs x=6 ∧ notch x a=l ∧ notch x b=r := by
  by_cases n : notch x a=l <;> by_cases o : notch x b=r <;>
    by_cases k : pairs x=6 <;> simp [ink,shade,n,o,k] at g ⊢

theorem painted_total (L : List (Box 6)) (a b : I) :
    sum3 (fun l => sum3 (fun r => total L (ink a b l r)))=C L 6 := by
  simp only [ink,collect_colour,C]

theorem full_axes (e : Six s t j a b c) {x : Box 6} (k : pairs x=6) :
    bit x s=1 ∧ bit x t=1 ∧ bit x j=1 ∧ back s t j x=3 := by
  rw [e.mass] at k
  rw [back_eq e]
  have := bits x s; have := bits x t; have := bits x j
  have := bits x a; have := bits x b; have := bits x c
  omega

theorem from_full (α : Letter) (e : Six s t j a b c) {x : Box 6}
    (k : pairs x=6) : ∃ u v, u≠α ∧ Spread s t j u v x := by
  obtain ⟨sx,_,jx,bx⟩ := full_axes e k
  obtain ⟨u,n,ux⟩ := band_hits x sx α
  obtain ⟨v,vx⟩ := touches x t
  exact ⟨u,v,n,ux,vx,jx,bx⟩

def flag (l r : Letter) : Nat := if l=r then 1 else 0

theorem single_flag {x : Box 6} (i₀ : bit x i=0) (l₀ : ht x i l=1) (r : Letter) :
    ht x i r=flag l r := by
  by_cases y : l=r
  · subst r; simp [l₀,flag]
  have := (split_hits x i y).1
  simp only [flag,y,ite_false]
  omega

end Ternary.Towhee
