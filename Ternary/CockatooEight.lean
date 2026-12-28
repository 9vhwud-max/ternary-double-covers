import Ternary.CockatooArea

/-! Eight cells covered once by each present colour. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem wing_fee (s t j a b : I) (u l r : Letter) (x : Box 6) :
    ht x s u*((1+bit x t)*((1+bit x j)*tone a b l r (wing s t j u) x)) =
      4*tone a b l r (panel s t j u) x+
      2*sum3 (fun v => tone a b l r (rim s t j u v) x)+
      2*sum3 (fun w => tone a b l r (rim s j t u w) x) := by
  rw [rim_total,rim_total,flip_back s j t]
  by_cases na : notch x a=l
  · by_cases nb : notch x b=r
    · rcases hit_cases x s u with sx|sx <;>
        rcases flag_alt x t with tx|tx <;>
        rcases flag_alt x j with jx|jx <;>
        by_cases bx : back s t j x=3 <;>
        simp [tone,shade,wing,Wing,panel,rk,Kestrel.mark,sx,tx,jx,bx,na,nb]
    simp [tone,shade,nb]
  simp [tone,shade,na]

/-- The three transverse entries of a present colour
occupy exactly eight cells, with multiplicity one there. -/
theorem eight_cells (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r : Letter) :
    Kestrel.surface (fun v w => cell L s t j u v w (tone a b l r (wing s t j u)))=
    8*total L (tone a b l r (panel s t j u)) := by
  rw [area_total]
  simp only [wing_fee,total_plus,total_scale]
  have n := one_rim h d e l r
  have g := one_rim h d.swap (Starling.flip e) l r
  rw [Sora.sum3tot] at n
  rw [Sora.sum3tot,panel_flip s j t] at g
  rw [n,g]
  omega

end Ternary.Cockatoo
