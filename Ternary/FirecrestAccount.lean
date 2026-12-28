import Ternary.FirecrestWords

/-! Add the two pointwise inequalities on the same list. -/
namespace Ternary.Firecrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def amountR (D : Nest) := total D.L (fun x => lowR (pairs x) (D.r x))
def amountS (D : Nest) := total D.L (fun x => reserve (pairs x) (D.r x))
def amountF (D : Nest) := total D.L (fun x => mix (D.q x) (D.r x))
def amountU (D : Nest) := total D.L (fun x => cap6 (pairs x))

theorem sum_one (D : Nest) :
    121*1458+1840*total D.L D.q+10*amountR D+920*amountS D+7*amountF D+
    760*D.vis 1+1488*D.vis 2+1840*D.vis 3 ≤ 824*D.L.length+1888*amountU D := by
  have v : total D.L (fun x => 2^pairs x)=1458 := volume D.cov
  rw [← v,← total_const D.L 824]
  simp only [amountR,amountS,amountF,amountU,Nest.vis,← total_scale,← total_plus]
  apply total_le; intro x p
  exact (per_occurrence D p).1

theorem sum_two (D : Nest) :
    144*total D.L D.q+2*amountR D+72*amountS D+3*amountF D+84*D.limited 1+
    40*D.vis 2+8*D.limited 2+144*D.vis 3 ≤ 360*D.L.length+9*1458+68*D.vis 1 := by
  have v : total D.L (fun x => 2^pairs x)=1458 := volume D.cov
  rw [← v,← total_const D.L 360]
  simp only [amountR,amountS,amountF,Nest.vis,Nest.limited,← total_scale,← total_plus]
  apply total_le; intro x p
  exact (per_occurrence D p).2

end Ternary.Firecrest
