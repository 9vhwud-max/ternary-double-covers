import Ternary.KingbirdSlack

/-! Every nonempty edge is the unique neighbour at each endpoint. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem pair_below (L : List (Box 6)) (i j : I) : Xij L i j≤nPair L i 2 := by
  rw [two_deg]
  exact sumI_ge _ j

theorem range_six (D : Hinge) (m : D.L.length=78) (i : I) :
    3≤nPair D.L i 2 ∧ (nPair D.L i 2≤5 ∨
      (nPair D.L i 2≤6 ∧ ∃ j, Xij D.L i j=4)) := by
  have p := prof D m
  have h := D.cov
  have hs := three_edges h p.point p.lines (marked_one D.one)
  have ha := three_edges h p.point p.lines (marked_one D.two)
  have hb := p.floor (pos_line p (eight D m).1)
  have hc := p.floor (pos_line p (eight D m).2)
  have tj := (J_four D m).1
  have jt := (Xij_symm D.L D.j D.t).trans tj
  have ht := pair_below D.L D.t D.j
  have hj := pair_below D.L D.j D.t
  have n := pair_sum D.L D.order
  rw [p.edges] at n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := D.order
  rcases all i with f|f|f|f|f|f <;> rw [f]
  · exact ⟨hs,.inl (by omega)⟩
  · exact ⟨by omega,.inr ⟨by omega,D.j,tj⟩⟩
  · exact ⟨by omega,.inr ⟨by omega,D.t,jt⟩⟩
  · exact ⟨ha,.inl (by omega)⟩
  · exact ⟨hb,.inl (by omega)⟩
  · exact ⟨hc,.inl (by omega)⟩

theorem single_edge (D : Hinge) (m : D.L.length=78) (i : I)
    (n : j≠k₀) : Xij D.L i j=0 ∨ Xij D.L i k₀=0 := by
  have p := prof D m
  have val := dichotomy p.cov p.point p.lines p.edges i
  have jv := val j
  have kv := val k₀
  rcases (range_six D m i).2 with x|⟨x,l,z⟩
  · have := other_pair D.L i n
    omega
  by_cases l₁ : j=l
  · subst l
    have := other_pair D.L i n
    omega
  have := other_pair D.L i l₁
  omega

end Ternary.Kingbird
