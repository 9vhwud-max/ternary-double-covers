import Ternary.TowheeEight

/-! At size 78 both outside rows must spend their entire allowance. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem all_paid (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    C L 6=8 ∧ Kestrel.surface (used L a b)=6 ∧
      Kestrel.cube (clash L s t a b α)=2 := by
  have := (tight_front h m d e).2.1
  have := full_count h d e
  have := six_tones h d f e
  have := two_rows h d f e
  omega

theorem each_row (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) {k : Letter} (n : k≠v) :
    Kestrel.surface (clash L s t a b α k)=1 := by
  have q := free_row h f e α
  have := one_row h d f e 0
  have := one_row h d f e 1
  have := one_row h d f e 2
  have z := (all_paid h m d f e).2.2
  unfold Kestrel.cube at z
  change Kestrel.surface (clash L s t a b α 0)+Kestrel.surface (clash L s t a b α 1)+
    Kestrel.surface (clash L s t a b α 2)=2 at z
  rcases three_letters v with rfl|rfl|rfl <;>
    rcases three_letters k with rfl|rfl|rfl <;> first | exact False.elim (n rfl) | omega

end Ternary.Towhee
