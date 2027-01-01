import Ternary.SkylitPriceKeep

/-! The total number of marks of any kept list. -/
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
theorem single (b : Box n) :
    total (fun w => bit (read (sig b) w))=2^n := by
  have a (w : Win n) : bit (read (sig b) w)=
      IbisWindow.charge false (sig b) w + IbisWindow.charge true (sig b) w := by
    unfold IbisWindow.charge
    cases IbisSettle.oddStars w <;> cases read (sig b) w <;> rfl
  simp only [a,SkylitInside.add]
  change IbisWindow.cost false (sig b) (windows n)+IbisWindow.cost true (sig b) (windows n)=_
  rw [IbisCount.even,IbisCount.odd,IbisExterior.cost]

theorem sum (L : List (Box n)) : total (TernMeasure.count L)=2^n*L.length := by
  induction L with
  | nil =>
    change total (fun _ : Win n => 0)=2^n*0
    rw [SkylitInside.zero,Nat.mul_zero]
  | cons b L ih =>
    change total (fun w => bit (read (sig b) w)+TernMeasure.count L w)=_
    rw [SkylitInside.add,single,ih,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]

end Ternary.SkylitPrice
