import Ternary.StarlingPrice

/-! No new colour is needed for the five-pair parents. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Every rank-five colour is also represented at rank six. -/
theorem represented (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (n : dye a b l r x≠0) :
    0<total L (ink a b l r) := by
  obtain ⟨u,_,g⟩ := joint_test h m d f e l
  obtain ⟨_,q,a₀,b₀⟩ := dye_data n
  have ne : r≠u := by
    intro i
    have k := g x p (.inl q)
    simp [a₀,b₀,i,Towhee.flag] at k
    omega
  have miss : total L (ink a b l u)=0 := by
    apply Sora.vanish; intro y py
    apply Classical.byContradiction; intro k
    obtain ⟨_,qy,ay,by'⟩ := ink_data k
    have k₀ := g y py (.inr qy)
    simp [ay,by',Towhee.flag] at k₀
    omega
  have y := (all_paid h m d f e).2.1
  have t₀ := sum_eq_cap (g:=fun _ => 2) (two_tones h d f e) y l
  obtain ⟨o,ro,uo⟩ := third_letter r u
  rw [Sora.perm3 _ ne.symm ro.symm uo] at t₀
  have z₀ : Towhee.used L a b l u=0 := by simp [Towhee.used,miss]
  have z₁ : Towhee.used L a b l o≤1 := by unfold Towhee.used; split <;> decide
  by_cases z₂ : total L (ink a b l r)=0
  · have z₃ : Towhee.used L a b l r=0 := by simp [Towhee.used,z₂]
    omega
  omega

theorem at_most_one_dye (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (l r u k y : Letter) :
    cell L s t j u k y (dye a b l r) ≤ 1 := by
  by_cases i : 0<cell L s t j u k y (dye a b l r)
  · have := single_use h m d f e i; omega
  omega

end Ternary.Starling
