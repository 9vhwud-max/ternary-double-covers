import Ternary.ChiffchaffCurtain

/-! Each repeated colour reaches each letter on the last two front axes. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

theorem strip_le_two (h : Double L) (d : Band L s t j α)
    (e : Six s t j a b c) (i : I) (l r u k : Letter) :
    strip L s i u k (ink a b l r)≤2 :=
  Nat.le_trans (strip_le _ _ _ _ _ _) (Nat.le_trans (cut_le_total _ _ _ _)
    (reserve_alpha h d e l r).1)

theorem row_single (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) :
    strip L s t α v (ink a b l r)=1 := by
  obtain ⟨w,z,n,q⟩ := second_repeat h m d f e l r
  obtain ⟨k,vk,_⟩ := third_letter v v
  obtain ⟨o,vo,ko⟩ := third_letter v k
  exact (row_split h d f e n p q vk vo ko).1

theorem row_pos (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (k : Letter) :
    1≤strip L s t α k (ink a b l r) := by
  by_cases vk : v=k
  · subst k; exact Nat.le_of_eq (row_single h m d f e p).symm
  obtain ⟨w,z,n,q⟩ := second_repeat h m d f e l r
  have := row_three h d f e n p q vk
  have := strip_le_two h d e t w z α k
  omega

theorem find_row (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (p : total L (ink a b l r)=2) :
    ∃ k, v≠k ∧ strip L s t α k (ink a b l r)=2 := by
  apply Classical.byContradiction; intro no
  have le (k : Letter) : strip L s t α k (ink a b l r)≤1 := by
    by_cases n : v=k
    · subst k; exact reserve_t h f e α l r
    have g : strip L s t α k (ink a b l r)≠2 := fun x => no ⟨k,n,x⟩
    have := strip_le_two h d e t l r α k
    omega
  have := sum_bound (g:=fun _ => 1) le
  rw [row_total h d e p] at this
  simp only [sum3] at this
  omega

theorem column_pos (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (y : Letter) :
    1≤strip L s j α y (ink a b l r) := by
  obtain ⟨w,z,n,q⟩ := second_repeat h m d f e l r
  obtain ⟨k,vk,x⟩ := find_row h d f e p
  have := covered h d f e n p q vk y
  have := row_three h d f e n p q vk
  have := in_strip L (ink a b w z) s t j α k y
  have := in_column L (ink a b l r) s t j α k y
  omega

end Ternary.Chiffchaff
