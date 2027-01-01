import Ternary.SkylitDarkOne

/-! Local demands and the number of fully contained dark windows. -/
namespace Ternary.SkylitDark
open Cycle Lift
set_option maxHeartbeats 11700000
set_option maxRecDepth 11706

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
theorem subset (v : Safe L X) (p : Incl Y X) : Safe L Y :=
  fun _ h => v _ (SkylitSum.larger p h)

theorem paired (u : Paired L) (v : Safe L X) : Demand L X 2 := by
  intro w t
  have h : TernMeasure.count L w≠0 := fun e => v w t (TernMeasure.dark.mpr e)
  have f := TernMeasure.even u w
  omega

theorem restrict (v : Demand L X r) (p : Incl Y X) : Demand L Y r :=
  fun _ h => v _ (SkylitSum.larger p h)

def debt (L : List (Box n)) (X : Set n) :=
  SkylitInside.total fun w => if enclosed X w && (TernMeasure.count L w == 0) then 1 else 0

theorem debtZero (v : Safe L X) : debt L X=0 := by
  have t : (fun w => if enclosed X w && (TernMeasure.count L w == 0) then 1 else 0)=
      (fun _ : Win n => 0) := by
    funext w
    cases a : enclosed X w with
    | false => rfl
    | true =>
      have e : TernMeasure.count L w≠0 := fun z => v _ a (TernMeasure.dark.mpr z)
      simp [e]
  rw [debt,t,SkylitInside.zero]

end Ternary.SkylitDark
