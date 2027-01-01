import Ternary.SorrelCensusUnique

/-! The full price cannot be used more than twice. -/
namespace Ternary.SorrelCensus
open Cycle Lift
set_option maxHeartbeats 13900000
set_option maxRecDepth 13906

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
open SorrelChamber (stub weight ticket)
variable [DecidableEq ι]
theorem bill (h : Sep I w L) (d : L.Nodup) (p : 0≤a) (r : 2*a≤1)
    {v : List Slot} (len : v.length=I.length) :
    tot (pairs L) (fun e => across (stub a w e) I v) ≤
      2*across (fun _ => weight a) I v := by
  by_cases k : ∃ e∈pairs L, across (stub a w e) I v≠0
  · obtain ⟨e,t,b⟩ := k
    apply SorrelRows.charge d t
    · intro q _
      apply SorrelCollision.mono
      · exact fun _ _ => (SorrelChamber.ok p r _ _ _).1
      exact fun _ _ => (SorrelChamber.ok p r _ _ _).2
    exact fun _ s => unique h t s len a b
  rw [SorrelSum.same (g:=fun _ => 0),SorrelSum.zero]
  · apply Rat.mul_nonneg (by decide)
    apply SorrelCollision.nonneg
    intro _ t
    exact Rat.le_trans (SorrelChamber.ok p r 0 0 t).1 (SorrelChamber.ok p r 0 0 t).2
  exact fun x y => Classical.byContradiction fun z => k ⟨x,y,z⟩

end Ternary.SorrelCensus
