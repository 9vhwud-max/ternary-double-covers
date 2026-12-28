import Ternary.StarlingDye

/-! No second occurrence of a colour may meet one of its rank-five occurrences. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k y : Letter}

theorem jointly_below (d : Band L s t j α) (e : Six s t j a b c) (l r u k y : Letter) :
    cell L s t j u k y (dye a b l r) +
      cell L s t j u k y (fun x => if pairs x=6 then 1 else 0) ≤
      Kestrel.count L s t j 3 u k y := by
  rw [← cell_add]
  apply cell_le; intro x p _ _ _
  by_cases n : dye a b l r x=0
  · by_cases q : pairs x=6
    · simp [n,q,rk,Kestrel.mark,(full_axes e q).2.2.2]
    simp [n,q]
  obtain ⟨i,q,_⟩ := dye_data n
  simp [i,q,rk,Kestrel.mark,(five_axes d e p q).1]

theorem three_high (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (n : 0<cell L s t j u k y (dye a b l r)) :
    3≤Kestrel.count L s t j 3 u k y := by
  by_cases i : u=α
  · subst u
    by_cases q : v=k
    · subst k
      have := high_count h f (cycleSix e) y α
      have := (alternative h f y α).1
      unfold Kestrel.count rk at *
      rw [cell_rot L s t j,back_rot s t j]
      omega
    have := full_strip h m d f e q y
    have := jointly_below d e l r α k y
    omega
  have := high_count h (d u i) e k y
  have := (alternative h (d u i) k y).1
  omega

theorem single_use (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (n : 0<cell L s t j u k y (dye a b l r)) :
    cell L s t j u k y (dye a b l r) + cell L s t j u k y (ink a b l r) ≤ 1 := by
  obtain ⟨x,p,g⟩ := obtain_point n
  have q : both a b l r x≠0 := by
    unfold both
    by_cases n₀ : dye a b l r x=0
    · simp [n₀] at g
    omega
  have i := mask_price h e (joint_colour h m d f e p q) u k y
  unfold both at i
  rw [cell_add] at i
  have := three_high h m d f e n
  omega

end Ternary.Starling
