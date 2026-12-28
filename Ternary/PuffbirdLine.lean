import Ternary.PuffbirdFixed

/-! Pay half on rank zero and subtract the six high masks. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- The entry with rear rank zero uses two cells along a line,
so place only half its price on each. -/
def half (F : Nat → Nat) (r : Nat) := if r=0 then F 0/2 else F r

theorem line_bill (d : Slot L true s t j u) (e : Six s t j a b c)
    (v : Letter) {F : Nat → Nat} (z : 2*(F 0/2)=F 0) :
    sum3 (fun w => cell L s t j u v w (unit s t j (half F))) =
    cutFee L s u (fun x => ht x t v*F (back s t j x))+
      F 3*total L (Tinamou.chosen s t j u v) := by
  unfold Kestrel.cell cutFee
  rw [Sora.sum3tot,← total_scale,← total_plus]
  apply Sora.same; intro x p
  simp only [Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
  change _ = ht x s u*_+_
  rcases hit_cases x s u with i|i
  · simp [i,Tinamou.chosen,Spread]
  rcases hit_cases x t v with g|g
  · simp [g,Tinamou.chosen,Spread]
  have := back_cap e x
  rcases (show back s t j x=0 ∨ back s t j x=1 ∨ back s t j x=2 ∨
      back s t j x=3 by omega) with k|k|k|k
  · simp [i,g,unit,half,Tinamou.chosen,Spread,((J_shape d p i).1 k).2,k,z]
  · simp [i,g,unit,half,Tinamou.chosen,Spread,((J_shape d p i).2 (.inl k)).2,k]
  · simp [i,g,unit,half,Tinamou.chosen,Spread,((J_shape d p i).2 (.inr k)).2,k]
  rcases flag_alt x j with q|q <;>
    simp [i,g,unit,half,Tinamou.chosen,Spread,k,q] <;> omega

end Ternary.Puffbird
