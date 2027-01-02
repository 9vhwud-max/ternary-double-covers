import Ternary.GentianMeetingSum

/-! Exactly the same residual mass from both endpoints. -/
namespace Ternary.GentianMeeting
open Cycle Lift
set_option maxHeartbeats 17920000
set_option maxRecDepth 17926

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
theorem same (A : List (Box (n+1))) (x : Window n) (a : Fin 3) (v : Bool) :
    residue (units A (endAt (.one a) v,x)) (firstLoss (.one a) v)=
    residue (units A (endAt (.one a) (!v),x)) (firstLoss (.one a) (!v)) := by
  rw [resSum,resSum]
  apply congrArg
  funext C
  unfold firstLoss
  rw [commonHead a v C.1]

end Ternary.GentianMeeting
