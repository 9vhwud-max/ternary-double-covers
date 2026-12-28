import Ternary.PuffbirdLedger

/-! The table applies simultaneously to all parents in the same cover. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem certificate (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (y : Letter) :
    576*R L s t j+42*basePay L+
    1728*(atLetter L s α+S L j+total L (Cacique.escape s t j α v))+
    576*atLetter L j y+210*offPrice L t v+80*offPrice L j y+
    288*total L (exchange s t j α v y)+144*capacityD L s t j α v y+
    onTwo L s α (fixedS s t j)+cutFee L t v (fixedT s t j)+
    onTwo L s α (meetCell s t j v y) ≤
    5760*L.length+1728*(C L 6+nGap L t 5)+
    onTwo L s α (colS s t j y)+cutFee L t v (colT s t j y)+
    onTwo L s α (meetRow s t j v) := by
  rw [← total_const L 5760]
  simp only [R,basePay,atLetter,Goldfinch.S,offPrice,capacityD,onTwo,cutFee,C,nGap,
    ← total_scale,← total_plus]
  apply total_le
  intro x px
  have z := arithmetic (allowed h m d f e y px)
  have k := combine e x
  unfold front at k
  rw [k] at z
  unfold lower upper at z
  rw [turn,gap_t] at z
  exact z

end Ternary.Puffbird
