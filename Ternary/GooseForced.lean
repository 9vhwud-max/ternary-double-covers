import Ternary.GooseBlank

/-! Excluding both rear centres as line directions. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem no_centre (r : Sparse L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    nPair L c 1≠3 := by
  intro q
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at₀,aj,bc,bt,bj,ct,cj,tj,all⟩ := f.sep
  have l := (r.hub q).2 j cj.symm
  have ci : c≠i := by
    intro h; subst i
    have := disjoint r f g m
    omega
  have p := (success r f g m (no_rod r f g m q)).1
  have h := r.hub_load q (r.empty_three q p sc.symm cj)
  have b₀ : Xij L t i=4 := by
    have := lift_centre g
    have := (r.hub q).2 i ci.symm
    rcases r.range t i with k|k|k
    · omega
    · have := r.only_three k p; grind -lia
    exact k
  have k : Xij L t j=0 := by
    rcases r.range t j with l|l|l
    · exact l
    · have := r.only_three p l; grind -lia
    have := r.only_four b₀ l
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ij,_⟩ := g.sep
    contradiction
  have z : Xij L a b=0 := by
    rcases r.range a b with l|l|l
    · exact l
    · have := r.only_three p l; grind -lia
    have y : i=a ∨ i=b := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,is₀,ij,_⟩ := g.sep
      have ti := g.sep.2.2.1
      have := all i; grind -lia
    rw [Xij_symm] at b₀
    rcases y with rfl|rfl
    · have := r.only_four b₀ l; grind -lia
    rw [Xij_symm] at l
    have := r.only_four b₀ l; grind -lia
  have S := Palmchat.switch (Motacilla.rear_cycle f.sep)
  have := lift_pair f
  have := fronts r.cov m f g
  have := skips S L
  have := r.triples m S
  omega

theorem forced_front (r : Sparse L) (m : L.length=78)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j) :
    nPair L j 1=3 := by
  have := no_centre r m f g
  have := no_centre r m g f
  have := three_lines r.cov m f g r.point r.lines
  omega

end Ternary.Goose
