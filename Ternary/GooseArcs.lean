import Ternary.GooseCaps

/-! Joint codegree lower bounds from the nine double cuts. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem side_arc (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (n : b≠i) :
    3≤Thornbill.edge L s b 3 := by
  obtain ⟨_,sb,_,_,sj,_,_,_,_,bc,_,bj,_⟩ := f.sep
  have y := (r.hub (forced_front r m f g)).2
  have := y s sj; have := y b bj
  have := cut58 r.cov f.ab
  have := r.paid_cut sb
  have := free_degree r m f g n
  have h := bars r m f g
  have := h.2.2 b bc
  omega

theorem shared_arc (r : Sparse L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L t v d b i s j) :
    3≤Thornbill.edge L s b 3 ∧ 3≤Thornbill.edge L t b 3 ∧
    5≤2*nPair L j 2+2*Thornbill.edge L j b 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,bc,_,bj,_⟩ := f.sep
  obtain ⟨_,_,_,_,_,_,_,_,_,bi,_⟩ := g.sep
  refine ⟨side_arc r m f g bi,side_arc r m g f bc,?_⟩
  have := forced_front r m f g
  have := (r.hub this).2 b bj
  have := free_degree r m f g bi
  have := pair_below L j b
  have := Groundjay.two_axes r.cov bj.symm
  have := r.paid_cut bj.symm
  omega

theorem Sparse.min3 (r : Sparse L) (q : nPair L i 1=0) :
    3≤nPair L i 2 := by
  obtain ⟨z,F,k⟩ := Birch.charge r.cov r.point r.lines
  have n : i≠z := by
    rw [Thornbill.line_eq] at q
    intro y; subst i
    have := k.centre
    omega
  exact Nat.le_trans (k.chosen i n).2 (pair_below L i _)

end Ternary.Goose
