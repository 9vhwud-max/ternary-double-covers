import Ternary.CockatooWing

/-! Summing a one-sided complement and the full plane incidence. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem rim_total (s t j a b : I) (u l r : Letter) (x : Box 6) :
    sum3 (fun v => tone a b l r (rim s t j u v) x) =
      if notch x a=l ∧ notch x b=r ∧ bit x t=0 ∧ ht x s u=1 ∧ bit x j=1 ∧
        back s t j x=3 then 1 else 0 := by
  let D := notch x a=l ∧ notch x b=r ∧ bit x t=0 ∧ ht x s u=1 ∧ bit x j=1 ∧
      back s t j x=3
  have f (v : Letter) : tone a b l r (rim s t j u v) x =
      ht x t v * (if D then 1 else 0) := by
    rcases hit_cases x t v with y|y <;>
      simp only [D,tone,shade,rim,Tinamou.chosen,Spread,y] <;> grind
  simp only [f,Kestrel.sum_right,hit_sum]
  unfold D
  split <;> simp_all

theorem area_total (L : List (Box 6)) (s t j : I) (u : Letter) (F : Weight) :
    Kestrel.surface (fun v w => cell L s t j u v w F)=
      total L (fun x => ht x s u*((1+bit x t)*((1+bit x j)*F x))) := by
  simp only [Kestrel.surface,Kestrel.cell,Sora.sum3tot,Kestrel.sum_mul,
    Kestrel.sum_right,hit_sum]

end Ternary.Cockatoo
