import Ternary.SkylitPriceTotal

/-! Equality in the local dimension estimate determines every single window count. -/
namespace Ternary.SkylitPort
open Cycle Lift
set_option maxHeartbeats 11830000
set_option maxRecDepth 11836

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
open IbisSum (keep)
def Exact (L : List (Box n)) (X : Set n) (r : Nat) :=
  ∀ w, TernMeasure.count (keep L X) w=r*bit (enclosed X w)

theorem sharp (h : Demand L X r) (u : price L X=r*dim X) : Exact L X r := by
  intro w
  apply SkylitCount.exactSum (f:=fun z => r*bit (enclosed X z))
    (g:=TernMeasure.count (keep L X)) (SkylitPrice.lower h) _ w
  rw [SkylitPrice.sum,SkylitInside.scale,SkylitInside.counted,←IbisSum.exactPrice,u,
    Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (SkylitRegion.lower _)

theorem every (g : Exact L X r) (h : enclosed X w=true) :
    TernMeasure.count L w=r := by
  have a := g w
  rw [SkylitPrice.restrict _ h,h] at a
  simpa [bit] using a

end Ternary.SkylitPort
