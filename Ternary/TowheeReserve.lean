import Ternary.TowheeStrip

/-! At most one occurrence of each colour in any marked plane. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem on_mark (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r : Letter) :
    cutFee L s u (ink a b l r)≤1 := by
  have y (w : Letter) : strip L s t u w (ink a b l r)≤1 := by
    apply Nat.le_trans _ (chosen_pair h d e w l r)
    apply total_le
    intro x _
    by_cases n : ink a b l r x=0
    · simp [n]
    obtain ⟨m,k,ax,bx⟩ := ink_data n
    obtain ⟨_,_,jx,b⟩ := full_axes e k
    rcases hit_cases x s u with a₀|a₀ <;> rcases hit_cases x t w with b₀|b₀ <;>
      simp [a₀,b₀,m,shade,Tinamou.chosen,Spread,jx,b,ax,bx]
  have q := sum_bound (g:=fun _ => 1) y
  have z (x) (_ : x∈L) (n : ink a b l r x≠0) : bit x t=1 :=
    (full_axes e (ink_data n).2.1).2.1
  rw [twice_cut z] at q
  simp only [sum3] at q
  omega

theorem reserve_alpha (h : Double L) (d : Band L s t j α)
    (e : Six s t j a b c) (l r : Letter) :
    total L (ink a b l r)≤2 ∧
    (total L (ink a b l r)=2 → cutFee L s α (ink a b l r)=2) := by
  have z (x) (_ : x∈L) (n : ink a b l r x≠0) : bit x s=1 :=
    (full_axes e (ink_data n).2.1).1
  have p := twice_total z
  have q (u) (n : u≠α) := on_mark h (d u n) e l r
  have le := cut_le_total L s α (ink a b l r)
  simp only [sum3] at p
  rcases three_letters α with rfl|rfl|rfl
  · have := q 1 (by decide); have := q 2 (by decide); omega
  · have := q 0 (by decide); have := q 2 (by decide); omega
  have := q 0 (by decide); have := q 1 (by decide); omega

theorem reserve_t (h : Double L) (f : Slot L true t j s v)
    (e : Six s t j a b c) (α l r : Letter) :
    strip L s t α v (ink a b l r)≤1 := by
  rw [across_strip]
  exact Nat.le_trans (strip_le _ _ _ _ _ _) (on_mark h f (cycleSix e) l r)

end Ternary.Towhee
