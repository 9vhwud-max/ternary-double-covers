import Ternary.LaplandMasks

/-! A joint obstruction for the lines and a lower bound on the front cost. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem rods (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    C L 0+C L 1+Xij L s c+Xij L t i≤nPair L j 1+8 := by
  obtain ⟨_,_,sc,_⟩ := f.sep
  obtain ⟨_,_,ti,_⟩ := g.sep
  rw [← edge_eq L sc,← edge_eq L ti]
  have p : C L 0+C L 1+Thornbill.edge L s c 2+Thornbill.edge L t i 2 ≤
      nPair L j 1 + total L (rearCut s t j u 1) + total L (rearCut t s j v 1) +
      total L (spare s t j u v) := by
    simp only [C,nPair,Thornbill.edge,←total_plus]
    apply total_le; intro x r; exact (box_prices f g r).1
  rw [one_three f,one_three g] at p
  have := spare_two h m f g
  omega

theorem fronts (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    15≤Xij L s j+Xij L t j+tri L s t j := by
  obtain ⟨_,_,_,_,sj,_⟩ := f.sep
  obtain ⟨_,_,_,_,tj,_⟩ := g.sep
  rw [← edge_eq L sj,← edge_eq L tj]
  have p : total L (rearCut s t j u 0)+total L (rearCut t s j v 0)≤
      Thornbill.edge L s j 2+Thornbill.edge L t j 2+tri L s t j+
      total L (jointFront s t j u v) := by
    simp only [Kingbird.tri,Thornbill.edge,←total_plus]
    apply total_le; intro x r; exact (box_prices f g r).2
  rw [front_twelve f,front_twelve g,exactly9 h m f g.minimum] at p
  omega

end Ternary.Lapland
