import Ternary.SeriemaOpposite

/-! An escaping tip on the third column forces a second tip in the other direction. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- Interchange the two front axes if a tip misses the wrong column. -/
theorem switch_axes (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (n : l≠w ∨ r≠z)
    (q : cell L s t j α o ε (ink a b w z)=2)
    (j₀ : Kestrel.count L s t j 3 α o ε=2) (vo : v≠o)
    (εy : ε≠y) (uα : u≠α)
    {x : Box 6} (px : x∈L) (i : Tip s t j a b u y l r x) (tx : ht x t v=0) :
    ∃ X∈L, Tip s j t a b u o l r X ∧ ht X j y=0 := by
  obtain ⟨X,g,sp,la,rb⟩ := outside_mask h m d f e p uα o
  have xo := ((split_hits x t vo).2 i.bt).resolve_left (by omega)
  have y₀ := row_omission h (d u uα) e px i xo g sp la rb
  have f₀ : pairs X≠5 := no_five h m d f e p g la rb
  have f₁ : pairs X≠6 := no_full h d e p n q j₀ εy g sp.2.1 y₀ la rb
  obtain ⟨sx,ox,jx,rx⟩ := sp
  have := bits X s; have := bits X t
  have k := combine e X
  unfold front at k
  have t₁ : bit X t=0 := by omega
  have t₂ : bit X s=0 := by omega
  rw [flip_back s t j] at rx
  exact ⟨X,g,⟨sx,ox,t₂,jx,t₁,rx,la,rb⟩,y₀⟩

end Ternary.Seriema
