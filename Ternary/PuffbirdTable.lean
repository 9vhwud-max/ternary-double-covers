import Ternary.PuffbirdPrices

/-! The kernel checks all admissible rows of the seven-parameter table. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

set_option synthInstance.maxSize 8192 in
theorem arithmetic {S A T V J Y r : Nat} (p : admit S A T V J Y r) :
    lower S A T V J Y r (S+T+J+r) ≤ upper S A T V J Y r (S+T+J+r) := by
  have k : ∀ (s a t v j y : Fin 2) (n : Fin 4),
      admit s a t v j y n → lower s a t v j y n (s.val+t.val+j.val+n.val) ≤
        upper s a t v j y n (s.val+t.val+j.val+n.val) := by
    unfold admit
    decide +kernel
  have q := p
  unfold admit at q
  exact k ⟨S,by omega⟩ ⟨A,by omega⟩ ⟨T,by omega⟩ ⟨V,by omega⟩
    ⟨J,by omega⟩ ⟨Y,by omega⟩ ⟨r,by omega⟩ p

end Ternary.Puffbird
