import Ternary.SolitaireAccount

/-! A gap of 240 units when three A-related planes are marked. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A three-mark A configuration pays a budget independent of any size assumption.
The numerator at size 78 permits at most 282 pair flags. -/
theorem price_aa (h : Double L) (f : Frame L s u a b c t j)
    (g : Frame L a v s b c t j) (k : Frame L b w s a c t j) :
    96*total L pairs+2832≤384*L.length := by
  have r := sum_bound f g w
  rw [bill_at f,bill_at g,bill_at k,cross_bill h f,cross_bill h f.ab,
    cross_bill h g.ab] at r
  have y : total L (fun x => 2^pairs x)=1458 := volume h
  have := centre_cut h c
  have pl := Palmchat.lower_PL L h
  have js : 18≤jCut L s := full_cut h s
  have ja : 18≤jCut L a := full_cut h a
  have jb : 18≤jCut L b := full_cut h b
  omega

theorem no_aa (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (g : Frame L a v s b c t j) (k : Frame L b w s a c t j) : False := by
  have := price_aa h f g k
  have := (floor753 h m).2
  omega

end Ternary.Solitaire
