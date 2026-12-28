import Ternary.GoldfinchFour

/-! Two simultaneous lower bounds for the high fee. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem high_first (f : Slot L true t j s v) : 10≤total L (H s t j) := by
  rw [← (Killdeer.costs f).1]
  unfold cutFee Killdeer.top rk Killdeer.free H highFee
  rw [← back_rot s t j]
  apply total_le
  intro x _
  change ht x t v * _ ≤ _
  rcases hit_cases x t v with a|a <;> rcases flag_alt x s with b|b <;>
    by_cases k : back s t j x=3 <;> simp [a,b,Kestrel.mark,k]

theorem high_next (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    8+nGap L s 5≤total L (H s t j) := by
  have a : cutFee L t v (knot t j s)+cutFee L j w (knot j s t)+nGap L s 5≤
      total L (H s t j) := by
    unfold cutFee knot rk Killdeer.free nGap H highFee
    rw [← back_rot t j s,← back_rot s t j,← total_plus,← total_plus]
    apply total_le
    intro x _
    have := combine e x; have := back_cap e x
    have := bits x s; have := bits x t; have := bits x j
    change ht x t v * _ + ht x j w * _ + _ ≤ _
    unfold Chough.gap
    simp only [front] at *
    rcases flag_alt x s with sa|sa
    · by_cases b : back s t j x=3
      · have := hit_cases x t v; have := hit_cases x j w
        rcases flag_alt x t with ta|ta <;> rcases flag_alt x j with ja|ja <;>
          simp [sa,b,Kestrel.mark,ta,ja] <;> split <;> omega
      have z : pairs x≠5 := by omega
      simp [sa,Kestrel.mark,b,z]
    simp [sa]
  rw [(Killdeer.costs f).2,(Killdeer.costs g).2] at a
  exact a

end Ternary.Goldfinch
