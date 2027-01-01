import Ternary.SkylitRateEscape

/-! A cost concentrated on one window is bounded by the total. -/
namespace Ternary.SkylitCount
open Cycle Lift
set_option maxHeartbeats 11810000
set_option maxRecDepth 11816

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
open SkylitMass (share unit fee pick)
open SkylitSlots (marks)
open SkylitSide (budget outlay)
open SkylitBound (loss Cross)
theorem bound {f : Win n → Nat} (w : Win n) : f w≤total f := by
  suffices ∀ A : List (Win n), w∈A → f w≤(A.map f).sum from
    this _ (IbisWindow.all w)
  intro A
  induction A with
  | nil => simp
  | cons x A ih =>
    intro a
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|u
    · omega
    · have t := ih u; omega

theorem contact (v : enclosed X w=true) (t : read (sig g) w=true) :
    IbisSum.meets X g=true := by
  cases e : IbisSum.meets X g with
  | true => rfl
  | false =>
    have a := SkylitBudget.localCost g X
    rw [SkylitAnchor.zero e,marks] at a
    have b := bound (f:=fun w => bit (enclosed X w)*bit (read (sig g) w)) w
    rw [v,t] at b
    exact False.elim (Nat.not_le_of_lt (show 0<bit true*bit true by decide)
      (Nat.le_trans b a))

end Ternary.SkylitCount
