import Ternary.PuffbirdLow

/-! Demand 76 on the unselected six cells, retaining overlap. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- The two collision cells have rear volume 38 apiece outside
the two full witnesses. Each occurrence reaches at most the smaller
of its two available counts of letters on t and j. -/
theorem double_demand (h : Double L) (e : Six s t j a b c)
    (q : Puffin.Frame L s t j a b α v k o δ ε y l r w z) :
    76≤capacityD L s t j α v y := by
  have a₀ := low_cell h e q.countL
  have a₁ := low_cell h e q.countR
  change 38+38≤_
  rw [← congrArg (fun n => n+38) a₀,← a₁]
  unfold Kestrel.cell capacityD
  rw [← total_plus]
  apply total_le; intro x _
  exact twice_low x s t j α v k o δ ε y
    q.vk q.vo q.ko q.de q.dy q.ey (fun X => massLow (back s t j X))

end Ternary.Puffbird
