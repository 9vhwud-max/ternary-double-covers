import Ternary.GentianChannelsView

/-! Survivor mass expressed before filtering. -/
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
def firstLoss (s : Side) (v : Bool) (C : Box (n+1)) := lost v s C.1

theorem resSum (A : List (Box (n+1))) (x : Window n) (y : Cut)
    (g : Box (n+1) → Nat) :
    residue (units A (y,x)) g =
      total A (fun C => if vol x C.2=1 then
        (if overlap y C.1=1 then 1-g C else 0) else 0) := by
  unfold residue units
  induction A with
  | nil => rfl
  | cons C A ih =>
    simp [vol,unitProduct] at ih
    by_cases r : vol x C.2=1 <;> by_cases h : overlap y C.1=1 <;>
      simp [vol,unitProduct,h,r,ih]

end Ternary.GentianMeeting
