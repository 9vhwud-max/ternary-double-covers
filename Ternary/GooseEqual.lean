import Ternary.GooseArcs

/-! The same-centre contradiction and the cost of distinct centres. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem equal_centre (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v a b c s j) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,aj,_,_,bj,_,cj,_⟩ := f.sep
  have z := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have y := (r.hub (forced_front r m f g)).2
  have k : nPair L j 2=0 := by
    have u := other_pair L c z.1
    rw [Xij_symm L c s,Xij_symm L c t] at u
    have := (paid r m f g).1
    have := pair_below L s c; have := pair_below L t c
    have := r.min3 (y a aj); have := r.min3 (y b bj)
    have := r.degree j
    have := pair_sum L z
    have := r.edges
    omega
  have p : 9≤arcs L s t j b := by
    have := shared_arc r m f g; unfold arcs; omega
  have q : 9≤arcs L s t j a := by
    have := shared_arc r m f.ab g.ab; unfold arcs; omega
  have := r.blank (y c cj)
  have := r.degree c
  have := (paid r m f g).2
  have := (capacities z L).1
  have := r.triples m z
  omega

theorem side_seven (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v c b a s j) :
    7≤Thornbill.edge L s b 3+Thornbill.edge L t b 3 := by
  obtain ⟨_,_,_,_,_,ab,ac,_,_,_,_⟩ := f.sep
  have y := other_pair L b ac
  rw [Xij_symm L b a,Xij_symm L b c] at y
  have x := free_degree r m f g ab.symm
  have := shared_arc r m f g
  have := r.range a b
  have := r.range c b
  by_cases p : Xij L a b=0
  · have := lift_arc f p
    omega
  have q : Xij L c b=0 := by omega
  have := lift_arc g q
  omega

end Ternary.Goose
