import Ternary.BataraClose

/-! No doubled direction and a depth bound on every axis. -/
namespace Ternary.Batara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Motacilla Swiftlet Lorikeet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
/-- Two parallel size-41 planes are impossible in any exact six-dimensional
double cover of size 78, whether or not other axes carry minima. -/
theorem no_double_mark (h : Double L) (m : L.length=78) (s : I) :
    many L s ≤ 1 := by
  apply Classical.byContradiction
  intro h'
  obtain ⟨D,_,_,p⟩ := alongJ h m (s:=s) (by omega)
  exact reject_0t D p

theorem depth_floor (h : Double L) (m : L.length=78) (s : I) :
    125 ≤ depth L s := by
  have := no_double_mark h m s
  have := count_cost h s
  omega

theorem equality (h : Double L) (m : L.length=78) (s : I) (b : depth L s=125) :
    many L s=1 ∧ Ready L s := by
  have := no_double_mark h m s
  have := count_cost h s
  exact ⟨by omega,(count_axis L s).2.2 (by omega)⟩

end Ternary.Batara
