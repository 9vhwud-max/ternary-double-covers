import Ternary.KingletDepth

/-! The low part of the doubled-axis degree. -/
namespace Ternary.Mesite
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- Degree contributed by the first three nonzero ranks. -/
def degree (L : List (Box 6)) (s : I) :=
  nPair L s 1+nPair L s 2+nPair L s 3

theorem axis_split (L : List (Box 6)) (s : I) :
    Goldfinch.S L s = degree L s+nPair L s 4+nPair L s 5+C L 6 := by
  rw [← Chough.top L s]
  simp only [degree,nPair,Goldfinch.S,← total_plus]
  apply Sora.same; intro x _
  have z : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  have := pairs_le x
  rcases flag_alt x s with e|e
  · simp [e,Chough.bar]
  have v : pairs x=1 ∨ pairs x=2 ∨ pairs x=3 ∨ pairs x=4 ∨
      pairs x=5 ∨ pairs x=6 := by omega
  rcases v with a|a|a|a|a|a <;> simp [Chough.bar,e,a]

theorem minimum20 (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    nPair L s 1=0 ∧ 3≤nPair L s 2 ∧ nPair L s 2≤6 ∧ nPair L s 5≤10 ∧
    20≤nPair L s 2+nPair L s 3 := by
  obtain ⟨y,w,k⟩ := double_caps h p
  obtain ⟨a,b,_,_,_,f,g⟩ := ranks78 h m p
  have := (axis_counts h m p).1
  have := (depths h m p).1
  have := axis_price h s
  have := halves L s 5
  have := three_edges h a b ((count_axis L s).2.2 (by omega))
  have : nPair L s 2≤6 := two_cap h p 1 3 (fun _ r => (listed h r).2.1)
  have t := axis_split L s
  unfold degree at t
  omega

end Ternary.Mesite
