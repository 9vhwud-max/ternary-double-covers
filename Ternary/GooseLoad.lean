import Ternary.GooseCentre

/-! A line hub with no edge requires at least eleven triples. -/
namespace Ternary.Goose
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Sparse.triples (r : Sparse L) (m : L.length=78) (z : Six s t j a b c) :
    C L 3≤24 := by
  have := seven_masks r.cov m z
  have p := (floor754 r.cov m).2
  rw [sum6 L (fun k => k)] at p
  have := r.point; have := r.lines; have := r.edges
  have := vol6 r.cov; have := size6 L
  omega

theorem Sparse.empty_three (r : Sparse L) (a : nPair L c 1=3)
    (b : Xij L s j=3) (x : c≠s) (y : c≠j) : nPair L c 2=0 := by
  have z (k : I) : Xij L c k=0 := by
    rcases r.range c k with n|n|n
    · exact n
    · have := r.only_three n b; grind -lia
    have := pair_below L c k
    have := (r.hub a).1
    omega
  rw [two_deg,Zinc.deg,show Xij L c=fun _ => 0 from funext z,sumI_zero]

theorem hub_child {B : List (Box 5)} (h : Double B)
    (y : C B 0≤3) (p : C B 1=0) : 11≤C B 2 := by
  have := vol5 h
  have := (Yarrow.layers5 h).2.1
  omega

theorem Sparse.hub_load (r : Sparse L) (q : nPair L i 1=3) (z : nPair L i 2=0) :
    11≤nPair L i 3 := by
  have y : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have w : faceSum L i 2=nGap L i 2+2*nPair L i 3 := Chough.transfer L i 2
  have := halves L i 1; have := halves L i 2
  have := r.lines; have := r.edges
  have p (v : Letter) : 11≤C (restrictList L i v) 2 := by
    apply hub_child (restrict_double r.cov i v)
    · have a : C (restrictList L i v) 0≤nGap L i 0+nPair L i 1 := Chough.cap L i v 0
      have := halves L i 0; have := r.point; omega
    have a : C (restrictList L i v) 1≤nGap L i 1+nPair L i 2 := Chough.cap L i v 1
    omega
  have := p 0; have := p 1; have := p 2
  unfold faceSum at w
  omega

end Ternary.Goose
