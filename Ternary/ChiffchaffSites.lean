import Ternary.ChiffchaffReach

/-! The two collisions cannot share their third coordinate. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

theorem site_info (h : Double L) (d : Band L s t j α) (e : Six s t j a b c)
    (q : cell L s t j α k y (ink a b l r)=2) :
    total L (ink a b l r)=2 ∧ strip L s t α k (ink a b l r)=2 ∧
    strip L s j α y (ink a b l r)=2 := by
  have := in_strip L (ink a b l r) s t j α k y
  have := in_column L (ink a b l r) s t j α k y
  have := strip_le_two h d e t l r α k
  have := strip_le_two h d e j l r α y
  have := strip_le L s t α k (ink a b l r)
  have := cut_le_total L s α (ink a b l r)
  have := (reserve_alpha h d e l r).1
  omega

theorem distinct_sites (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (vk : v≠k) (vo : v≠o) (ko : k≠o)
    (p : cell L s t j α k u (ink a b l r)=2)
    (q : cell L s t j α o y (ink a b w z)=2) : (l≠w ∨ r≠z) ∧ u≠y := by
  obtain ⟨il,tk,ju⟩ := site_info h d e p
  obtain ⟨iw,to',jy⟩ := site_info h d e q
  have n : l≠w ∨ r≠z := by
    by_cases t₁ : l=w
    · by_cases t₂ : r=z
      · subst w; subst z
        have g := row_total h d e il
        rw [Sora.perm3 _ vk.symm vo.symm ko] at g
        have := row_single h m d f e il
        omega
      exact .inr t₂
    exact .inl t₁
  refine ⟨n,?_⟩
  intro g
  subst y
  have := duo_column h d f e n α u
  omega

theorem occupied (e : Six s t j a b c)
    (p : cell L s t j α k u (ink a b l r)=2)
    (z : Kestrel.count L s t j 3 α k u=2)
    {x : Box 6} (g : x∈L) (sx : ht x s α=1) (tx : ht x t k=1)
    (jx : ht x j u=1) (bx : back s t j x=3) : pairs x=6 := by
  have y := p.trans z.symm
  have w := Sora.flawless (by
    intro o _
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    by_cases n : ink a b l r o=0
    · simp [n]
    obtain ⟨i,j',_⟩ := ink_data n
    simp [i,rk,Kestrel.mark,(full_axes e j').2.2.2]) y g
  have p₀ : ink a b l r x=1 := by
    simpa [sx,tx,jx,rk,Kestrel.mark,bx] using w
  exact (ink_data (show ink a b l r x≠0 by omega)).2.1

end Ternary.Chiffchaff
