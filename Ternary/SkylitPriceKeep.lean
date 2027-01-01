import Ternary.SkylitCountTight

/-! On enclosed windows discarding all misses preserves the exact count. -/
namespace Ternary.SkylitPrice
open Cycle Lift
set_option maxHeartbeats 11820000
set_option maxRecDepth 11826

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
theorem restrict (L : List (Box n)) (e : enclosed X w=true) :
    TernMeasure.count (keep L X) w=TernMeasure.count L w := by
  unfold keep
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.filter_cons]
    cases a : IbisSum.meets X b with
    | true => simp only [ite_true,TernMeasure.count,ih]
    | false =>
      have q : read (sig b) w=false := by
        cases f : read (sig b) w
        · rfl
        · have k := SkylitCount.contact e f; rw [a] at k; contradiction
      simp [TernMeasure.count,ih,q,bit]

theorem lower (h : Demand L X r) (w : Win n) :
    r*bit (enclosed X w)≤TernMeasure.count (keep L X) w := by
  cases v : enclosed X w with
  | true => rw [restrict _ v]; simpa [bit] using h w v
  | false => simp [bit]

end Ternary.SkylitPrice
