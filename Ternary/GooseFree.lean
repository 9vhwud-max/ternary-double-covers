import Ternary.GooseBars

/-! Any rear non-centre in both frames has degree at most four. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem free_degree (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (p : b≠i) : nPair L b 2≤4 := by
  have q : Xij L s c+Xij L t i+nPair L b 2≤C L 2 := by
    obtain ⟨sa,sb,sc,_,_,ab,_,_,_,bc,bt,bj,_,_,_,_⟩ := f.sep
    obtain ⟨_,_,ti,_,_,_,_,_,_,_,_,_,_,_,_,N⟩ := g.sep
    have z : b=d ∨ b=e := by have := N b; grind -lia
    rw [←edge_eq L sc,←edge_eq L ti]
    simp only [C,nPair,Thornbill.edge,← total_plus]
    apply total_le; intro x _
    have := f.sep.mass x
    have := g.sep.mass x
    have y : bit x b≤bit x d+bit x e := by rcases z with h|h <;> rw [h] <;> omega
    unfold bothAt Chough.bar
    split <;> split <;> split <;> split <;> omega
  have := (paid r m f g).1
  have := r.edges
  omega

theorem Sparse.paid_cut (r : Sparse L) (l : i≠j) :
    cutPL L i j=6+4*(nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
      Xij L i j+2*Thornbill.edge L i j 3) := by
  have e : cutPL L i j=3*C L 0+2*C L 1+
      4*(nPair L i 1+nPair L j 1+nPair L i 2+nPair L j 2+
        Thornbill.edge L i j 2+2*Thornbill.edge L i j 3) := by
    simp only [C,cutPL,nPair,Thornbill.edge,← total_scale,← total_plus]
    exact Sora.same (fun x _ => row_cross x l)
  rw [edge_eq L l,r.point,r.lines] at e; exact e

end Ternary.Goose
