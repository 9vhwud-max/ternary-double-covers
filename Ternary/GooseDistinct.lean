import Ternary.GooseEqual

/-! Excluding the alternative rear ordering by the triple capacity bound. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem distinct_centre (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v c b a s j) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,aj,_,_,bj,_,cj,_⟩ := f.sep
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have y := r.hub (forced_front r m f g)
  have u : nPair L a 2+nPair L c 2+nPair L j 2 ≤ 12 := by
    have := pair_sum L z
    have := (paid r m f g).1
    have := pair_below L s c; have := pair_below L t a
    have := r.min3 (y.2 b bj); have := r.edges
    omega
  have q : 12≤Thornbill.edge L j b 3+nPair L a 3+nPair L c 3 := by
    have := r.blank (y.2 a aj)
    have := r.blank (y.2 c cj)
    have := r.degree j
    have := (shared_arc r m f g).2.2
    by_cases p : nPair L j 2=0
    · have := r.degree a
      have := r.degree c
      omega
    omega
  have := (paid r m f g).2
  have := side_seven r m f g
  have a₀ := (capacities z L).2
  unfold arcs at a₀
  have := r.triples m z
  omega

end Ternary.Goose
