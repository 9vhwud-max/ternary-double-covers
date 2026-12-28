import Ternary.JuniperParallel

/-! A triple that sees a spoke costs an extra triple at its blank endpoint. -/
namespace Ternary.Juniper
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem pair_bar (L : List (Box 6)) (i j : I) :
    2*Thornbill.edge L i j 3≤Zinc.bar L i j := by
  simp only [Thornbill.edge,Zinc.bar,←total_scale]
  apply total_le; intro x _
  change 2*bothAt i j 3 x ≤ (1+bit x i)*
    (if pairs x=2+bit x i then bit x j else 0)
  rcases flag_alt x i with y|y <;> rcases flag_alt x j with z|z <;>
    simp [bothAt,y,z] <;> grind

/-- The first extra edge over a matching forces at least nine triples
at the blank endpoint if any triple sees both ends. -/
theorem spoke_tax (r : Profile L) (ij : i≠j)
    (z : nPair L i 1=0) (w : nPair L j 1=3)
    (e : nPair L i 2=3) (f : Xij L i j=3) :
    2*Thornbill.edge L i j 3+48≤6*nPair L i 3 := by
  obtain ⟨p,k⟩ := keep i j ij
  have y (u : Letter) := child_room (restrict_double r.cov i u) (cut_low r z e u).1
      (cut_low r z e u).2 (cut_line r ij z w e f k u)
  have t : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  have q : sum3 (fun v => Zinc.deg (restrictList L i v) p) = Zinc.bar L i j :=
    Zinc.bar_eq L k
  simp only [sum3] at q
  unfold faceSum at t
  have := halves L i 2; have := r.edges
  have := pair_bar L i j
  have := y 0; have := y 1; have := y 2
  omega

end Ternary.Juniper
