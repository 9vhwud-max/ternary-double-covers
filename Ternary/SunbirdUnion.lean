import Ternary.SunbirdCoupons

/-! Summing on the actual list, including the common masks. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem union_bound (f : Frame L s u a b c t j) (g : Frame L t v a b c s j) (w : Letter) :
    22+22+Kestrel.count L s t j 1 u v w+2*Kestrel.count L s t j 2 u v w+
      total L (chosen s t j u v) ≤ tax L s t j a b c+rowSize L s t u v := by
  have rot (x : Box 6) : back t s j x=back s t j x := by
    unfold back front; omega
  have a₀ := plane22 f
  have a₁ := plane22 g
  have z : 22+22=cutFee L s u (coupons s t j)+cutFee L t v (coupons t s j) := by rw [a₀,a₁]
  rw [z]
  simp only [cutFee,Kestrel.count,Kestrel.cell,rowSize,tax,← total_scale,← total_plus]
  apply total_le; intro x p
  have m (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have n (i : I) (l : Letter) : ht x i l<2 := by have := hit_cases x i l; omega
  simp only [coupons,rk,Tinamou.chosen,Tinamou.Spread,rot,J_back f]
  exact overlap512 ⟨_,m s⟩ ⟨_,m t⟩ ⟨_,m j⟩ ⟨_,m a⟩ ⟨_,m b⟩ ⟨_,m c⟩
    ⟨_,n s u⟩ ⟨_,n t v⟩ ⟨_,n j w⟩ (Palmchat.accepts f p) (Palmchat.accepts g p)

end Ternary.Sunbird
