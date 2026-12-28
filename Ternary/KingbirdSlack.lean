import Ternary.KingbirdUnion

/-! The two remaining axes can use at most eight triples each. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem J_four (D : Hinge) (m : D.L.length=78) :
    Xij D.L D.t D.j=4 ∧ 16≤tri D.L D.s D.t D.j+tri D.L D.a D.t D.j := by
  have r := prof D m
  have := common_count D
  have := dichotomy r.cov r.point r.lines r.edges D.t D.j
  omega

theorem top_room (e : Six s t j a b c) (L : List (Box 6)) :
    tri L s t j+tri L a t j+nPair L b 3≤C L 3 ∧
    tri L s t j+tri L a t j+nPair L c 3≤C L 3 := by
  have k (i : I) (q : i=b ∨ i=c) : tri L s t j+tri L a t j+nPair L i 3≤C L 3 := by
    simp only [tri,nPair,C,←total_plus]
    apply total_le; intro x _
    have := e.mass x
    obtain rfl | rfl := q <;> unfold pin Chough.bar <;>
      split <;> split <;> split <;> split <;> omega
  exact ⟨k b (.inl rfl),k c (.inr rfl)⟩

theorem eight (D : Hinge) (m : D.L.length=78) :
    nPair D.L D.b 3≤8 ∧ nPair D.L D.c 3≤8 := by
  have := top_room D.order D.L
  have := J_four D m
  have := (prof D m).triples
  omega

theorem pos_line (r : Profile L) (d : nPair L i 3≤8) : 0<nPair L i 2 := by
  have := r.basic i
  have := halves L i 1
  have := r.lines
  omega

theorem Profile.floor (r : Profile L) (d : 0<nPair L i 2) : 3≤nPair L i 2 := by
  rw [two_deg] at d ⊢
  by_cases y : ∃ j, Xij L i j≠0
  · obtain ⟨j,jp⟩ := y
    have h : Xij L i j≤Zinc.deg L i := sumI_ge _ j
    have := dichotomy r.cov r.point r.lines r.edges i j
    omega
  have z (j : I) : Xij L i j=0 := by
    apply Classical.byContradiction; intro q
    exact y ⟨j,q⟩
  simp [Zinc.deg,show Xij L i=(fun _ => 0) from funext z,sumI_zero] at d

end Ternary.Kingbird
