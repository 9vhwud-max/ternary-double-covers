import Ternary.StarlingHue

/-! The joint rank-five and rank-six cost per colour. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {o k : I}

theorem one_fee (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (ec : Six i o k a b c) (vis : ∀ l r, total L (ink a b l r)=2 →
      ∀ u, 1≤cutFee L i u (ink a b l r))
    (n : ∀ l r, Apart L i o k (hue a b i l r) (ink a b l r)) (l r : Letter) :
    total L (hue a b i l r)+total L (ink a b l r) ≤ 2*Towhee.used L a b l r := by
  have t (x : Box 6) (px : x∈L) (u : hue a b i l r x≠0) :
      bit x i=0 ∧ bit x o=1 ∧ bit x k=1 := by
    obtain ⟨qi,q⟩ := hue_info u
    have p := (dye_data q).2.1
    obtain ⟨_,_,_⟩ := mated d e px p
    rw [ec.mass] at p
    have := bits x o; have := bits x k
    omega
  have g (x : Box 6) (_ : x∈L) (u : ink a b l r x≠0) :
      bit x i=1 ∧ bit x o=1 ∧ bit x k=1 := by
    obtain ⟨p,q,y,_⟩ := full_axes ec (ink_data u).2.1
    exact ⟨p,q,y⟩
  by_cases q : total L (ink a b l r)=0
  · have p : total L (hue a b i l r)=0 := by
      apply Sora.vanish; intro x px
      apply Classical.byContradiction; intro jx
      have := represented h m d f e px (hue_info jx).2
      omega
    simp [p,q]
  simp only [Towhee.used,q,ite_false]
  have := (reserve_alpha h d e l r).1
  by_cases z : total L (ink a b l r)=2
  · have := charge_two (n l r) t g (vis l r z)
    omega
  have := charge_one (n l r) t g (by omega)
  omega

end Ternary.Starling
