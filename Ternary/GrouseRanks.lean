import Ternary.GrouseWidths

/-! The sum of projected ranks with all pair multiplicities retained. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem rank_bill (h : Double L) (m : L.length=78) (d : Violet.Full L s) :
    nPair L s 2 ≤ 3 ∧ nPair L s 3 ≤ 24 ∧
    nGap L s 2+2*nPair L s 3=48 ∧
    Skylark.W L+C L 6=708+3*nPair L s 2+2*nPair L s 3+nPair L s 4 := by
  have a : nGap L s 0+2*nPair L s 1=0 := notches h d 0
  have b : nGap L s 1+2*nPair L s 2=9 := notches h d 1
  have c : nGap L s 2+2*nPair L s 3=48 := notches h d 2
  have l : nGap L s 3+2*nPair L s 4=12 := notches h d 3
  have e : nGap L s 4+2*nPair L s 5=36 := notches h d 4
  have f : nGap L s 5+2*nPair L s 6=18 := notches h d 5
  have := halves L s 0; have := halves L s 1; have := halves L s 2
  have := halves L s 3; have := halves L s 4; have := halves L s 5
  have := bottom L s; have := Chough.top L s; have := size6 L
  have := Hazel.base_price h
  refine ⟨by omega,by omega,c,?_⟩
  unfold Skylark.W
  rw [sum6 L (fun k => 6+k)]
  omega

end Ternary.Grouse
