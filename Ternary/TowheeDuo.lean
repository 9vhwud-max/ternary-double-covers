import Ternary.TowheeReserve

/-! Two colours together contribute at most two per front cell. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem colour_price (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (l r u k w : Letter) :
    Kestrel.count L s t j 3 u k w+7*cell L s t j u k w (ink a b l r)≤16 := by
  by_cases n : 0<total L (ink a b l r)
  · obtain ⟨x,p,q⟩ := obtain_point n
    exact mask_price h e (common_third h d f e p (Nat.ne_of_gt q)) u k w
  have y : cell L s t j u k w (ink a b l r)≤total L (ink a b l r) := by
    apply total_le
    intro x _
    rcases hit_cases x s u with p|p <;> rcases hit_cases x t k with q|q <;>
      rcases hit_cases x j w with z|z <;> simp [p,q,z]
  have := (volume3 h e u k w).1
  omega

theorem disjoint (e : Six s t j a b c) (n : l≠w ∨ r≠z)
    (u v k : Letter) (L : List (Box 6)) :
    cell L s t j u v k (ink a b l r)+cell L s t j u v k (ink a b w z)≤
      Kestrel.count L s t j 3 u v k := by
  rw [← cell_add]
  apply cell_le; intro x _ _ _ _
  by_cases p : ink a b l r x=0
  · by_cases q : ink a b w z x=0
    · simp [p,q]
    obtain ⟨y,g,_,_⟩ := ink_data q
    simp [p,y,rk,Kestrel.mark,(full_axes e g).2.2.2]
  obtain ⟨y,g,i,j'⟩ := ink_data p
  have q : ink a b w z x=0 := by
    apply Classical.byContradiction; intro m
    obtain ⟨_,_,x₀,y₀⟩ := ink_data m
    grind
  simp [y,q,rk,Kestrel.mark,(full_axes e g).2.2.2]

/-- Two distinct colours together use at most two copies in any cell,
even when the two rear masks have disjoint sets of omissions. -/
theorem duo (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z) (u k i : Letter) :
    cell L s t j u k i (ink a b l r)+cell L s t j u k i (ink a b w z)≤2 := by
  have := colour_price h d f e l r u k i
  have := colour_price h d f e w z u k i
  have := disjoint e n u k i L
  omega

end Ternary.Towhee
