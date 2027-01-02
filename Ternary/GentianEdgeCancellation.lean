import Ternary.GentianEdgeInactive

/-! Vanishing charges for the full filtered list. -/
namespace Ternary.GentianEdge
open Cycle Lift
set_option maxHeartbeats 17930000
set_option maxRecDepth 17936

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
theorem vanish (L : List α) (f : α → Nat) (h : ∀ b∈L, f b=0) :
    whole H L f=0 := by
  have p : total L f≤0*L.length :=
    total_limit L f fun b w => Nat.le_of_eq (h b w)
  rw [Nat.zero_mul] at p
  unfold whole
  split <;> omega

theorem vanish_other (A : List (Box (n+1))) (s : Side) (x : Window n) (v : Bool) :
    whole H (units A (endAt s (!v),x)) (firstLoss s v)=0 := by
  apply vanish
  intro C h
  have r : vol (d:=n+1) (endAt s (!v),x) C=1 := of_decide_eq_true (List.mem_filter.mp h).2
  change overlap (endAt s (!v)) C.1 * vol x C.2=1 at r
  rw [unitProduct] at r
  exact opposite s C.1 v r.1

end Ternary.GentianEdge
