import Ternary.MesiteTable

/-! The combined capacity of the high ranks. -/
namespace Ternary.Mesite
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem high_row (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) :
    hiCost s t j α x ≤ ceiling (pairs x) (bit x s) := by
  have y : allowedHigh (bit x s) (ht x s α) (bit x t+bit x j) (back s t j x) := by
    intro v
    obtain ⟨u,n,r⟩ := Puffbird.selected (s:=s) (α:=α) x v
    have := J_shape (d u n) p r
    omega
  have b (i : I) : bit x i<2 := by have := Kestrel.bits x i; omega
  have o : ht x s α<2 := by have := hit_cases x s α; omega
  have z := high_table ⟨_,b s⟩ ⟨_,o⟩ ⟨_,b t⟩ ⟨_,b j⟩
    ⟨back s t j x,by have := back_cap e x; omega⟩ y
  have w := combine e x
  unfold front at w
  dsimp only at z
  rw [w] at z
  unfold hiCost
  unfold high at z
  simp only [Nat.add_assoc] at z ⊢
  exact z

def above (L : List (Box 6)) (i : I) :=
  nPair L i 4+nPair L i 5+nPair L i 6

theorem high_cut (d : Band L s t j α) (e : Six s t j a b c) :
    above L t+above L j+2*above L s+onTwo L s α (atRank s fourFee)≤
    2*C L 4+5*nPair L s 5+2*nGap L s 5+4*C L 6 := by
  simp only [above,nPair,nGap,C,onTwo,← total_scale,← total_plus]
  apply total_le; intro x p
  have k := high_row d e p
  unfold hiCost ceiling at k
  simp only [Nat.add_assoc] at k ⊢
  exact k

end Ternary.Mesite
