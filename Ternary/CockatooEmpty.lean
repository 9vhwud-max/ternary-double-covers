import Ternary.CockatooCap

/-! Exactly two squares per first omission. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem empty_panel (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    ∃ r, total L (tone a b l r (panel s t j u))=0 ∧
      ∀ v, total L (tone a b l r (Tinamou.chosen s t j u v))=0 := by
  obtain ⟨r,g⟩ := missing_colour h d e l
  have z (v : Letter) : total L (tone a b l r (Tinamou.chosen s t j u v))=0 := by
    apply Sora.vanish
    intro x p
    by_cases m : Spread s t j u v x
    · by_cases q : notch x a=l
      · simp [tone,shade,g v x p m q]
      simp [tone,shade,q]
    simp [tone,shade,Tinamou.chosen,m]
  refine ⟨r,?_,z⟩
  have y := sum_bound (fun v => inside L s t j a b u v l r)
  rw [two_rows] at y
  simp [sum3,z] at y
  omega

theorem through_notch (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    total L (shade a l (panel s t j u))≤2 := by
  obtain ⟨r,z,_⟩ := empty_panel h d e l
  obtain ⟨i,k,p,q,n⟩ := Sora.other r
  rw [← collect_colour L b,Sora.perm3 _ p q n]
  change total L (tone a b l r _)+total L (tone a b l i _)+total L (tone a b l k _)≤2
  have := panel_cap h d e l i
  have := panel_cap h d e l k
  omega

theorem panel_two (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l : Letter) :
    total L (shade a l (panel s t j u))=2 :=
  sum_eq_cap (g:=fun _ => 2) (through_notch h d e)
    (by rw [collect_colour,panel_six d]; rfl) l

end Ternary.Cockatoo
