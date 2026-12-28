import Ternary.MesiteCosts

/-! At least 82 weighted low-rank incidences on the three distinguished axes. -/
namespace Ternary.Mesite
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem axis_degrees (L : List (Box 6)) (s : I) :
    degree L s+above L s=Goldfinch.S L s := by
  rw [axis_split,above,Chough.top]
  omega

theorem projection24 (h : Double L) (d : Band L s t j α) :
    onTwo L s α (atRank s fourFee)=24 := by
  obtain ⟨u,v,o,n,z⟩ := Sora.other α
  obtain ⟨_,_,_,f⟩ := d u o
  obtain ⟨_,_,_,g⟩ := d v n
  unfold onTwo
  rw [rest_total L s o n z,at_minimum h f.minimum,at_minimum h g.minimum]
  rfl

/-- All rank-four projections at the two minima are charged on top
of the J and doubled-axis incidences. -/
theorem capacity106 (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Band L s t j α) (e : Six s t j a b c) :
    above L t+above L j+2*above L s≤106 := by
  have k := high_cut d e
  have := projection24 h d
  obtain ⟨_,_,_,_,v,f,g⟩ := ranks78 h m p
  have := (minimum20 h m p).2.2.2.1
  have := halves L s 5
  omega

theorem low82 (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Band L s t j α) (e : Six s t j a b c) :
    82≤degree L t+degree L j+2*(nPair L s 2+nPair L s 3) := by
  have := capacity106 h m p d e
  have := axis_degrees L t
  have := axis_degrees L j
  have v := axis_degrees L s
  unfold degree at v
  obtain ⟨k,l⟩ := axis_counts h m p
  have := l t e.1
  have := l j e.2.1
  have := (minimum20 h m p).1
  omega

end Ternary.Mesite
