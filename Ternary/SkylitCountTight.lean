import Ternary.SkylitCountAt

/-! Equality for monotone window sums forces pointwise equality. -/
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
theorem exactSum {f g : Win n → Nat} (p : ∀ w, f w≤g w)
    (s : total g≤total f) (w : Win n) : g w=f w := by
  have a : ∀ A : List (Win n), (A.map f).sum≤(A.map g).sum := by
    intro A
    induction A with
    | nil => exact Nat.le_refl _
    | cons z A ih => exact Nat.add_le_add (p z) ih
  suffices ∀ A : List (Win n), w∈A → (A.map g).sum≤(A.map f).sum → g w=f w from
    this _ (IbisWindow.all w) s
  intro A
  induction A with
  | nil => simp
  | cons z A ih =>
    intro e h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at h
    have u := p z
    have v := a A
    rcases List.mem_cons.mp e with rfl|q
    · omega
    exact ih q (by omega)

end Ternary.SkylitCount
