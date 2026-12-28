import Ternary.KingbirdRange

/-! Three disjoint two-axis supports. -/
namespace Ternary.Kingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem matching (D : Hinge) (m : D.L.length=78) (i : I) :
    ∃ j, i≠j ∧ (Xij D.L i j=3 ∨ Xij D.L i j=4) ∧
      nPair D.L i 2=Xij D.L i j ∧ ∀ k, k≠j → Xij D.L i k=0 := by
  have p := prof D m
  have g : ∃ j, Xij D.L i j≠0 := by
    apply Classical.byContradiction
    intro q
    have z (j : I) : Xij D.L i j=0 := by
      apply Classical.byContradiction; intro r; exact q ⟨j,r⟩
    have f := (range_six D m i).1
    rw [two_deg] at f
    simp [Zinc.deg,show Xij D.L i=(fun _ => 0) from funext z,sumI_zero] at f
  obtain ⟨j,y⟩ := g
  have z (k : I) (n : k≠j) := (single_edge D m i n).resolve_right y
  refine ⟨j,?_,(dichotomy p.cov p.point p.lines p.edges i j).resolve_left y,?_,z⟩
  · intro e; simp [Xij,e] at y
  have f : Xij D.L i=fun k => Xij D.L i j*(if k=j then 1 else 0) := by
    funext k
    by_cases u : k=j
    · simp [u]
    simp [u,z k u]
  rw [two_deg,Zinc.deg,f,sumI_mul,sumI_delta,Nat.mul_one]
  simp

theorem costs (D : Hinge) (m : D.L.length=78) (i : I) :
    nPair D.L i 2=3 ∨ nPair D.L i 2=4 := by
  obtain ⟨_,_,_,_,_⟩ := matching D m i
  omega

theorem full_edge (D : Hinge) (m : D.L.length=78) (u : 0<Xij D.L i j) :
    nPair D.L i 2=Xij D.L i j := by
  obtain ⟨w,_,_,g,k⟩ := matching D m i
  by_cases l : j=w
  · rw [l]; exact g
  have := k j l
  omega

end Ternary.Kingbird
