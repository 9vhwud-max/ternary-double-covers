import Ternary.GooseParity

/-! A centre that carries all lines forces an edge to the shared front axis. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem success (r : Sparse L) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (m : L.length=78)
    (n : Xij L s c=0) :
    Xij L s j=3 ∧ nPair L s 2=3 := by
  have := r.odd f n
  have := spokes r.cov m f g
  have := pair_below L s j
  have := r.range s j
  omega

theorem Sparse.hub (r : Sparse L) (u : nPair L j 1=3) :
    nPair L j 2≤3 ∧ ∀ k, k≠j → nPair L k 1=0 := by
  obtain ⟨z,F,q⟩ := Birch.charge r.cov r.point r.lines
  rw [Thornbill.line_eq] at u
  have g : j=z := by
    apply Classical.byContradiction; intro n
    have := q.off j n
    omega
  subst z
  rw [two_deg]
  have := q.hub
  have := r.edges
  exact ⟨by omega,fun k n => (Thornbill.line_eq L k).trans (q.off k n)⟩

/-- If the three lines go along this centre, none of its spokes is paid
by an edge. All three must be genuine parent lines in this plane. -/
theorem no_rod (r : Sparse L) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (m : L.length=78)
    (q : nPair L c 1=3) : Xij L s c=0 := by
  obtain ⟨_,_,sc,st,_,_,_,_,_,_,_,_,_,cj,_⟩ := f.sep
  have y := (r.hub q).2 j cj.symm
  have := rods r.cov m f g
  have := r.lines
  rcases r.range s c with d|d|d
  · exact d
  · have p : Xij L t i=0 := by have := r.range t i; omega
    have := r.only_three d (success r g f m p).1
    grind -lia
  have z := pair_below L c s
  rw [Xij_symm] at z
  have := (r.hub q).1
  omega

theorem disjoint (r : Sparse L) (f : Frame L s u a b c t j)
    (g : Frame L t v d e c s j) (m : L.length=78) : nPair L j 1=3 := by
  rcases three_lines r.cov m f g r.point r.lines with p|p|p
  · exact p
  all_goals
    have x := success r f g m (no_rod r f g m p)
    have y := success r g f m (no_rod r g f m p)
    have := r.only_three x.1 y.1
    obtain ⟨_,_,_,st,_⟩ := f.sep
    grind -lia

end Ternary.Goose
