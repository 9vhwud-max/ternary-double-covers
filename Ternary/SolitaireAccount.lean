import Ternary.SolitaireBox

/-! Sum the common prices and pay for exactly four joint hits per pair. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def centrePay (L : List (Box 6)) (c : I) :=
  total L (fun x => (1+bit x c)*Avocet.fee (pairs x-bit x c))

theorem centre_cut (h : Double L) (c : I) : 3366≤centrePay L c :=
  Palmchat.lift_rank (n:=5) (b₀:=1122) Avocet.fee Avocet.base.valid h c

theorem sum_bound (f : Frame L s u a b c t j)
    (g : Frame L a v s b c t j) (w : Letter) :
    96*total L pairs+24*total L (fun x => pointLine (pairs x))+
      8*(jCut L s+jCut L a+jCut L b)+centrePay L c+
      cutFee L s u (bill a b c t j)+cutFee L a v (bill s b c t j)+
      cutFee L b w (bill s a c t j) ≤
    384*L.length+3*total L (fun x => 2^pairs x)+48*(
      cutFee L s u (pointsAt s t j a v)+cutFee L s u (pointsAt s t j b w)+
      cutFee L a v (pointsAt a t j b w)) := by
  rw [← total_const L 384]
  simp only [jCut,centrePay,cutFee,← total_scale,← total_plus]
  apply total_le
  intro x _
  exact price_per_box f g w x

theorem cross_bill (h : Double L) (f : Frame L s u a b c t j) (v : Letter) :
    cutFee L s u (pointsAt s t j a v)=4 :=
  four_per_letter h ⟨_,_,_,f⟩ (Palmchat.switch (Motacilla.rear_cycle f.sep)) v

end Ternary.Solitaire
