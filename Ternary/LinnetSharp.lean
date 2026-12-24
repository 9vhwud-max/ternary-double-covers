import Ternary.LinnetPrice
import Ternary.LinnetWitness

/-! Equality at 390. Two nested four-box crosses leave only a ternary line. -/
namespace Ternary.Linnet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

theorem sharp :
    (∀ L : List (Box 5), Double L → 390 ≤ low (C L 0) (C L 1) (C L 2) (C L 3)) ∧
    ∃ L : List (Box 5), Double L ∧ L.length=43 ∧
      low (C L 0) (C L 1) (C L 2) (C L 3)=390 := by
  refine ⟨fun _ => price, sample, sample_double, sample_ranks.1, ?_⟩
  obtain ⟨_,a,b,c,t,_⟩ := sample_ranks
  rw [a,b,c,t]
  decide +kernel

end Ternary.Linnet
