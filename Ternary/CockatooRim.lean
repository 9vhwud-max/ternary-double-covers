import Ternary.CockatooAccount

/-! Exact per-colour complement prices on both axes. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The extra pair is exactly in the row omitted by the square. -/
theorem forced_rim (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v l r : Letter) :
    total L (tone a b l r (rim s t j u v)) =
      total L (shade t v (tone a b l r (panel s t j u))) := by
  have k := pair_account (L:=L) (t:=t) (F:=tone a b l r (panel s t j u))
    (fun _ _ p => (panel_info (tint p).2.2.1).2.1) v
  have := row_account L s t j a b u v l r
  have := colour_row h d e v l r
  omega

theorem forced_column (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (w l r : Letter) :
    total L (tone a b l r (rim s j t u w)) =
      total L (shade j w (tone a b l r (panel s t j u))) := by
  rw [forced_rim h d.swap (Starling.flip e),panel_flip s t j]

theorem one_rim (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r : Letter) :
    sum3 (fun v => total L (tone a b l r (rim s t j u v)))=
      total L (tone a b l r (panel s t j u)) := by
  simp only [forced_rim h d e,collect_colour]

end Ternary.Cockatoo
