import Ternary.BellbirdSum

/-! Evaluate the minimum planes and the remaining volume. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem at_minimum (h : Double L) (m : Violet.Minimum L s u) (F : Nat → Nat) :
    cutFee L s u (atRank s F) = Violet.seven (fun a b c t j => F (a+b+c+t+j)) := by
  obtain ⟨a,b,c,t,j,g⟩ := frame_of_minimum h m
  refine Eq.trans ?_ (g.cost (fun a b c t j => F (a+b+c+t+j)))
  unfold cutFee Violet.row
  apply Sora.same; intro x _
  have e : outsideRank s x=bit x a+bit x b+bit x c+bit x t+bit x j := by
    have := g.sep.mass x; unfold outsideRank; omega
  unfold atRank
  rw [e] <;> rfl

theorem selected_costs (h : Double L) (d : Twin L s α) :
    onTwo L s α (atRank s due)=812 ∧
    onTwo L s α (atRank s fullFee)=192 := by
  obtain ⟨u,v,q,r,g⟩ := Sora.other α
  have k (F : Nat → Nat) : onTwo L s α (atRank s F)=
      2*Violet.seven (fun a b c t j => F (a+b+c+t+j)) := by
    unfold onTwo
    rw [rest_total L s q r g,at_minimum h (d u q),at_minimum h (d v r)]
    omega
  exact ⟨k due,k fullFee⟩

theorem mass (h : Double L) (s : I) (u : Letter) :
    cutFee L s u (atRank s (fun k => 2^k)) = 486 := by
  rw [by_rank,sum5 _ (fun k => 2^k)]
  have := vol5 (restrict_double h s u)
  omega

end Ternary.Bellbird
