import Ternary.TinamouPair

/-! At most six colours in a fixed row. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem collect_colour (L : List (Box 6)) (a : I) (f : Weight) :
    sum3 (fun l => total L (shade a l f))=total L f := by
  rw [Sora.sum3tot]
  apply Sora.same; intro x _
  rcases three_letters (notch x a) with p|p|p <;> simp [sum3,shade,p]

theorem chosen_two (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v l : Letter) :
    total L (shade a l (chosen s t j u v)) ≤ 2 := by
  obtain ⟨r,g⟩ := missing_colour h d e l
  have z : total L (shade b r (shade a l (chosen s t j u v)))=0 := by
    apply Sora.vanish
    intro x p
    by_cases m : Spread s t j u v x
    · by_cases q : notch x a=l
      · simp [shade,g v x p m q]
      simp [shade,q]
    simp [shade,chosen,m]
  rw [← collect_colour L b]
  have := chosen_pair h d e v l 0
  have := chosen_pair h d e v l 1
  have := chosen_pair h d e v l 2
  simp only [sum3]
  rcases three_letters r with rfl|rfl|rfl <;> omega

theorem row_cap (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (v : Letter) :
    total L (chosen s t j u v)≤6 := by
  rw [← collect_colour L a]
  exact sum_bound (g:=fun _ => 2) (chosen_two h d e v)

end Ternary.Tinamou
