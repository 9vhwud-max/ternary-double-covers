import Ternary.ChiffchaffSites

/-! Every rank-five parent reaches a marked plane. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- No rank-five parent is hidden in the six unselected cells. -/
theorem visible (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (q : pairs x=5) :
    (∃ u, u≠α ∧ ht x s u=1) ∨ (ht x t v=1 ∧ bit x j=1) := by
  by_cases y : ∃ u, u≠α ∧ ht x s u=1
  · exact .inl y
  have sx : bit x s=0 := by
    rcases flag_alt x s with b|b
    · exact b
    exact False.elim (y (band_hits x b α))
  obtain ⟨a₀,a₁⟩ := touches x s
  have sa : ht x s α=1 := by
    by_cases i : a₀=α
    · rwa [← i]
    exact False.elim (y ⟨a₀,i,a₁⟩)
  have ⟨tx,jx,bx⟩ : bit x t=1 ∧ bit x j=1 ∧ back s t j x=3 := by
    have := combine e x
    have := back_cap e x
    have := bits x t; have := bits x j
    unfold front at *
    omega
  rcases hit_cases x t v with hit₀|hit₁
  · obtain ⟨k,o,kv,ov,ko⟩ := Sora.other v
    obtain ⟨l,r,u,q₁,z₁⟩ := double_site h m d f e kv
    obtain ⟨w,z,i,q₂,z₂⟩ := double_site h m d f e ov
    have n := (distinct_sites h m d f e kv.symm ov.symm ko q₁ q₂).2
    have k₁ : ht x t k=1 := ((split_hits x t kv).2 tx).resolve_right (by omega)
    have k₂ : ht x t o=1 := ((split_hits x t ov).2 tx).resolve_right (by omega)
    rcases (split_hits x j n).2 jx with a|a
    · have := occupied e q₁ z₁ p sa k₁ a bx
      omega
    have := occupied e q₂ z₂ p sa k₂ a bx
    omega
  exact .inr ⟨hit₁,jx⟩

end Ternary.Chiffchaff
