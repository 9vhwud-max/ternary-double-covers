import Ternary.KingletRanks

/-! All fifteen exterior planes have size forty-two. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem depths (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    depth L s=124 ∧ ∀ i, s≠i → depth L i=126 := by
  obtain ⟨u,d⟩ := (count_axis L s).2.2 (by omega)
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h d
  have k := widths f.sep L
  obtain ⟨sa,sb,sc,st,sj,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  have z (i : I) (e : s≠i) : 126≤depth L i :=
    quiet_depth h (fun r => e (isolated h m p i r).symm)
  have := z a sa; have := z b sb; have := z c sc
  have := z t st; have := z j sj
  have := (equality78 h m p).2.1
  have := Grouse.at_least h m s
  refine ⟨by omega,?_⟩
  intro i r
  rcases q i with y|y|y|y|y|y
  · exact False.elim (r y.symm)
  all_goals rw [y]; omega

theorem axis_counts (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    Goldfinch.S L s=46 ∧ ∀ i, s≠i → Goldfinch.S L i=48 := by
  obtain ⟨k,l⟩ := depths h m p
  refine ⟨?_,?_⟩
  · rw [depth_eq,total_plus,total_const,m] at k
    unfold Goldfinch.S; omega
  intro i n
  have e := l i n
  rw [depth_eq,total_plus,total_const,m] at e
  unfold Goldfinch.S; omega

theorem exterior (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (n : s≠i) (v : Letter) : atLetter L i v=42 := by
  have k (u : Letter) : 42≤atLetter L i u :=
    unmarked h (fun q => n (isolated h m p i ⟨u,q⟩).symm)
  have y := (depths h m p).2 i n
  unfold depth at y
  rw [← letter_eq,← letter_eq,← letter_eq] at y
  have := k 0; have := k 1; have := k 2
  rcases three_letters v with rfl|rfl|rfl <;> omega

end Ternary.Kinglet
