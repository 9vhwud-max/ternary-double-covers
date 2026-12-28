import Ternary.KingletBox

/-! Sum the band inequality with no centre alignment. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem sum_K (d : Band L s t j α) (e : Six s t j a b c) :
    84*total L (fun x => pointLine (pairs x))+
    onTwo L s α (atRank s planeFee)+416*atLetter L s α+
    304*jSum L t j+208*rSum L a b c+
    6*(jCut L t+jCut L j)+
    8*(centreCost L a+centreCost L b+centreCost L c)+
    7*(stripe L t j a+stripe L t j b+stripe L t j c)+400*C L 6 ≤
    1440*L.length+512*(C L 5+2*C L 6) := by
  rw [← total_const L 1440]
  simp only [onTwo,atLetter,jSum,rSum,Goldfinch.S,jCut,centreCost,
    stripe,cutPL,C,← total_scale,← total_plus]
  apply total_le; intro x p
  exact per_box d e p

theorem twice_plane (h : Double L) (d : Band L s t j α) :
    onTwo L s α (atRank s planeFee)=36360 := by
  obtain ⟨u,v,o,n,z⟩ := Sora.other α
  obtain ⟨_,_,_,f⟩ := d u o
  obtain ⟨_,_,_,g⟩ := d v n
  unfold onTwo
  rw [rest_total L s o n z,at_minimum h f.minimum,at_minimum h g.minimum]
  rfl

end Ternary.Kinglet
