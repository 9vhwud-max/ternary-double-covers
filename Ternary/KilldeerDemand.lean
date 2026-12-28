import Ternary.KilldeerLedger

/-! Accounting for the one possible exceptional type. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem front_minimum (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (e : Six s t j a b c) :
    374≤depth L s+depth L t+depth L j ∧ C L 5+2*C L 6≤29 := by
  have y := four_marks h m
  rw [e.sum] at y
  have := count_cost h s; have := count_cost h t; have := count_cost h j
  have p : 374≤depth L s+depth L t+depth L j := by omega
  have r := raised h d e
  have z := widths e L
  have f := (floor752 h m).1
  have w := (Chough.limit h).1
  unfold account at w
  refine ⟨p,?_⟩
  by_cases l : 8≤C L 6 <;> omega

theorem demand (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (e : Six s t j a b c) :
    33+total L (small s t j) ≤ 2*total L (core s t j)+total L (leak s t j) := by
  have := ledger d e
  have := front_minimum h m d e
  omega

end Ternary.Killdeer
