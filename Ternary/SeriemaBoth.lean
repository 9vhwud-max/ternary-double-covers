import Ternary.SeriemaExchange

/-! Both repeated colours make a distinct payment in the spare column test. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem sum_two {F : Weight} (n : l≠w ∨ r≠z)
    (p : 1≤total L (tone a b l r F)) (q : 1≤total L (tone a b w z F)) :
    2≤total L F := by
  apply Nat.le_trans (Nat.add_le_add p q)
  rw [← total_plus]
  apply total_le; intro x _
  by_cases i : tone a b l r F x=0
  · by_cases g : tone a b w z F x=0
    · simp [i,g]
    simp [i,(tint g).2.2.2]
  obtain ⟨i₀,i₁,_,i₂⟩ := tint i
  have g : tone a b w z F x=0 := by
    apply Classical.byContradiction; intro k₀
    obtain ⟨q₀,q₁,_⟩ := tint k₀
    exact n.elim (fun a => a (i₀.symm.trans q₀)) (fun b => b (i₁.symm.trans q₁))
  simp [g,i₂]

theorem twice_paid (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (g : Puffin.Frame L s t j a b α v k o δ ε y l r w z) :
    2≤total L (exchange s t j α v y) := by
  have p := (site_info h d e g.left).1
  have q := (site_info h d e g.right).1
  have n : w≠l ∨ z≠r := g.colours.imp Ne.symm Ne.symm
  exact sum_two g.colours
    (exchanged h m d f e p g.colours g.right g.countR g.vo g.ey)
    (exchanged h m d f e q n g.left g.countL g.vk g.dy)

end Ternary.Seriema
