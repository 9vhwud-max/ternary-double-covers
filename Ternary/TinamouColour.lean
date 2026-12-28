import Ternary.TinamouOnce

/-! A pair of omitted letters determines the third; at least three pairs are forbidden. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem diagonal_letter (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    ∃ y∈L, ht y s u=1 ∧ back s t j y=0 ∧ ht y a l=1 := by
  obtain ⟨w,k⟩ := clear_at h d 0
  obtain ⟨y,p,i,_,_,n,z⟩ := from_site h d e k l
  exact ⟨y,p,i,n,z⟩

theorem third_notch (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x o : Box 6} (p : x∈L)
    (q : Spread s t j u v x) (f : o∈L) (g : Spread s t j u v o)
    (ax : notch x a=notch o a) (bx : notch x b=notch o b) :
    notch x c=notch o c := by
  obtain ⟨y,py,sy,ny,cy⟩ := diagonal_letter h d (rearSix e) (notch x c)
  have k := once h d e p q py sy ny
  have k' := once h d e f g py sy ny
  rw [ax,bx] at k
  apply Classical.byContradiction
  intro ne
  have := (split_hits y c ne).1
  have := (mark_axis (rearSix e) y).1 ny
  omega

theorem missing_colour (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    ∃ r, ∀ v, ∀ x∈L, Spread s t j u v x → notch x a=l → notch x b≠r := by
  obtain ⟨y,py,sy,ny,ay⟩ := diagonal_letter h d e l
  obtain ⟨r,by'⟩ := touches y b
  refine ⟨r,?_⟩
  intro v x p q f g
  have k := once h d e p q py sy ny
  rw [f,g] at k
  omega

end Ternary.Tinamou
