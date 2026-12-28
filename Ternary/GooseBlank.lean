import Ternary.GooseLoad

/-! Every blank axis has a degree price of at least 25. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem blank_child {B : List (Box 5)} (h : Double B) (p : C B 0=0) :
    14≤2*C B 1+C B 2 := by
  have := (Yarrow.layers5 h).1
  have := (Yarrow.layers5 h).2.1
  by_cases y : C B 1=6
  · have := vol5 h; omega
  omega

theorem Sparse.blank (r : Sparse L) (y : nPair L i 1=0) :
    25≤3*nPair L i 2+2*nPair L i 3 := by
  have q (v : Letter) : 14≤2*C (restrictList L i v) 1+C (restrictList L i v) 2 := by
    apply blank_child (restrict_double r.cov i v)
    have a : C (restrictList L i v) 0≤nGap L i 0+nPair L i 1 := Chough.cap L i v 0
    have := halves L i 0; have := r.point; omega
  have := q 0; have := q 1; have := q 2
  have := halves L i 1; have := halves L i 2
  have := r.lines; have := r.edges
  have v : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have w : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  unfold faceSum at v w
  omega

theorem skips (z : Six s t j a b c) (L : List (Box 6)) :
    tri L s t j+tri L s a b+nPair L c 3≤C L 3 := by
  simp only [Kingbird.tri,nPair,C,←total_plus]
  apply total_le; intro x _
  have := z.mass x
  unfold Kingbird.pin Chough.bar
  split <;> split <;> split <;> split <;> omega

end Ternary.Goose
