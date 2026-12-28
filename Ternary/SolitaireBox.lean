import Ternary.SolitaireGrid

/-! Read the three marks in a common parent. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def bill (a b c t j : I) : Weight := fun x =>
  label (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)

theorem bill_at (f : Frame L s u a b c t j) :
    cutFee L s u (bill a b c t j)=1280 := f.cost label

theorem price_per_box (f : Frame L s u a b c t j)
    (g : Frame L a v s b c t j) (w : Letter) (x : Box 6) :
    corePrice (pairs x) (bit x s) (bit x a) (bit x b) (bit x c)+
      ht x s u*bill a b c t j x+ht x a v*bill s b c t j x+
      ht x b w*bill s a c t j x ≤
    384+3*2^pairs x+48*(ht x s u*pointsAt s t j a v x+
      ht x s u*pointsAt s t j b w x+ht x a v*pointsAt a t j b w x) := by
  have b₀ (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  have d (i : I) (y : Letter) : ht x i y<2 := by have := hit_cases x i y; omega
  simp only [f.sep.mass x,pointsAt,rk,J_back f,J_back g,bill]
  exact compare512 ⟨_,b₀ s⟩ ⟨_,b₀ a⟩ ⟨_,b₀ b⟩ ⟨_,b₀ c⟩
    ⟨_,b₀ t⟩ ⟨_,b₀ j⟩ ⟨_,d s u⟩ ⟨_,d a v⟩ ⟨_,d b w⟩

end Ternary.Solitaire
