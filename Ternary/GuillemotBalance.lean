import Ternary.GuillemotRear

/-! Exact front charges for two doubled axes. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem one_bill (d : Band L s t j α) (f : Band L t j s β) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) :
    (1+bit x s)+(1+bit x t)+(1+bit x j)+small s t j x =
      4+2*core s t j x+(if pairs x=5 then 1 else 0)+2*(if pairs x=6 then 1 else 0) := by
  have k := front_rules d f p
  have := back_cap e x; have := front_cap s t j x
  have m : pairs x=front s t j x+back s t j x := by
    rw [back_eq e,e.mass]
    unfold front; omega
  have y : (1+bit x s)+(1+bit x t)+(1+bit x j)=3+front s t j x := by
    unfold front; omega
  rw [y]
  unfold small core heavy rk Kestrel.mark
  rcases (show front s t j x = 0 ∨ front s t j x = 1 ∨ front s t j x = 2 ∨
      front s t j x = 3 by omega) with w|w|w|w
  · simp [w]; split <;> split <;> omega
  · simp [w]; split <;> split <;> omega
  · have n : pairs x=5 := by omega
    simp [w,n]
  rcases (show back s t j x=0 ∨ back s t j x=3 by omega) with b|b <;> simp [m,w,b]

theorem balance (d : Band L s t j α) (f : Band L t j s β) (e : Six s t j a b c) :
    depth L s+depth L t+depth L j+total L (small s t j) =
      4*L.length+2*total L (core s t j)+C L 5+2*C L 6 := by
  rw [← total_const L 4]
  simp only [depth_eq,C,← total_scale,← total_plus]
  exact Sora.same (fun _ p => one_bill d f e p)

end Ternary.Guillemot
