import Ternary.MockingbirdExclusion

/-! Alignment with only one transverse mark and the residual cost. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem forced (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (n : u≠α) (o : r≠α) (p : u≠r) (e : Six s t j a b c) :
    ∃ l z, v≠l ∧ weak L s t j u l z=1 ∧ weak L s t j r l z=1 := by
  rcases dichotomy h m (d u n) (d r o) f p with ⟨l,z,k,q⟩|⟨w,k|k⟩
  · have y : v≠l := by
      intro y; subst l
      exact no_shared h m d f n e k
    exact ⟨l,z,y,k,q⟩
  · exact False.elim (no_shared h m d f n e k)
  exact False.elim (no_shared h m d f o e k)

theorem aligned_cost (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    total L (core s t j)≤15 ∧
    5+total L (small s t j)≤total L (leak s t j) ∧
    total L (small s t j)≤10 := by
  obtain ⟨u,r,n,o,p⟩ := Sora.other α
  obtain ⟨l,z,_,k,q⟩ := forced h m d f n o p e
  have := aligned_bound h d f e n o p k q
  have := cost35 h m d e
  have := reserve h m d f
  omega

end Ternary.Mockingbird
