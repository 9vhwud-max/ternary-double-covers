import Ternary.CockatooEmpty

/-! The same colours occur on all rows, columns and squares. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- For each ordered colour the square count agrees with the
mask count on each one of the three parallel lines. -/
theorem colour_row (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v l r : Letter) :
    total L (tone a b l r (Tinamou.chosen s t j u v)) =
      total L (tone a b l r (panel s t j u)) := by
  obtain ⟨w,z,g⟩ := empty_panel h d e l
  by_cases n : r=w
  · subst r; rw [z,g]
  obtain ⟨y,ry,wy⟩ := third_letter r w
  have x := pair_two h d e v l
  have x' := panel_two h d e l
  rw [← collect_colour L b,Sora.perm3 _ (Ne.symm n) ry.symm wy] at x x'
  have := chosen_pair h d e v l r; have := chosen_pair h d e v l y
  have := panel_cap h d e l r; have := panel_cap h d e l y
  have := g v
  unfold tone at *
  omega

theorem colour_column (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (w l r : Letter) :
    total L (tone a b l r (Tinamou.chosen s j t u w)) =
      total L (tone a b l r (panel s t j u)) := by
  rw [colour_row h d.swap (Starling.flip e),panel_flip s t j]

end Ternary.Cockatoo
