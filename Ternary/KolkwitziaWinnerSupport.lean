import Ternary.KolkwitziaCommonOmission

/-! Count common last entries without fixing a table. -/
namespace Ternary.KolkwitziaWinner
open Cycle Lift
set_option maxHeartbeats 19360000
set_option maxRecDepth 19366

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon

def accepts (R : List α → Prop) (y : List α) (z : α) := common R y [z]

theorem amount_one (X : List α) (R : List α → Prop) (y : List α) :
    amount X 1 (common R y)=total X (fun z => test (accepts R y z)) := by
  simp only [amount,sample_sum,sample_empty,total_cons,total_nil,Nat.add_zero,accepts]

end Ternary.KolkwitziaWinner
