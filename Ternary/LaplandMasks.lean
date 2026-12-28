import Ternary.LaplandPrices

/-! The two prices apply without identifying the two centres. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem box_prices (f : Frame L s u a b c t j) (g : Frame L t v d e i s j)
    {x : Box 6} (p : x∈L) :
    (if pairs x=0 then 1 else 0)+(if pairs x=1 then 1 else 0)+
        bothAt s c 2 x+bothAt t i 2 x ≤
      Chough.bar j 1 x+rearCut s t j u 1 x+rearCut t s j v 1 x+spare s t j u v x ∧
    rearCut s t j u 0 x+rearCut t s j v 0 x ≤
      bothAt s j 2 x+bothAt t j 2 x+Kingbird.pin s t j x+jointFront s t j u v x := by
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have rev : back t s j x=back s t j x := by unfold back front; omega
  have y : pairs x=bit x s+bit x t+bit x j+back s t j x := by
    have := z.mass x
    rw [J_back f]; omega
  have v₀ : bit x c ≤ back s t j x := by rw [J_back f]; omega
  have v₁ : bit x i ≤ back s t j x := by rw [←rev,J_back g]; omega
  have a₀ (p₀ : ht x s u=1) :=
    (J_shape (show Slot L true s t j u from ⟨a,b,c,f⟩) p p₀).1
  have a₁ (p₁ : ht x t v=1) :=
    (J_shape (show Slot L true t s j v from ⟨d,e,i,g⟩) p p₁).1
  simp only [rev] at a₁
  have m (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have n (i : I) (l : Letter) : ht x i l<2 := by have := hit_cases x i l; omega
  simp only [rearCut,rk,jointFront,spare,Kingbird.pin,bothAt,Chough.bar,rev,y]
  exact prices ⟨_,m s⟩ ⟨_,m t⟩ ⟨_,m j⟩ ⟨_,n s u⟩ ⟨_,n t v⟩ ⟨_,m c⟩ ⟨_,m i⟩
    ⟨_,Nat.lt_succ_of_le (back_cap z x)⟩ v₀ v₁ a₀ a₁

end Ternary.Lapland
