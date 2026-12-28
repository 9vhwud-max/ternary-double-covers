import Ternary.GoldfinchTransfer

/-! The second price excludes the remaining four-minimum pattern. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The minor bill now fails by a whole unit. -/
theorem exclude (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) : False := by
  obtain ⟨a₀,b₀,_⟩ := equality h m d f g e
  obtain ⟨u,r,n,y,o⟩ := Sora.other α
  obtain ⟨l,z,_,_,k,q⟩ := alignment h m d f g n y o e
  have := aligned_bound h d f e n y o k q
  have := nine h a₀ b₀ d f g e
  have := three_independent h a₀ b₀ d f g e
  have := (marked_totals h m d f g e).2
  have := high_first f
  have := front_minimum h m d e
  have := mass m e
  have := at_least h m s
  have := minor d e
  omega

theorem no_four (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Ready L t) (g : Ready L j) : False := by
  obtain ⟨u,n⟩ := any_other α
  obtain ⟨v,f⟩ := f
  obtain ⟨w,g⟩ := g
  obtain ⟨a,b,c,x⟩ := d u n
  exact exclude h m d ((d u n).across h f) ((d u n).swap.across h g).swap (J_order x.sep)

end Ternary.Goldfinch
