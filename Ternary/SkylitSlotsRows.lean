import Ternary.SkylitAnchorLoss

/-! Marks from a specified pattern on windows fully inside the other region. -/
namespace Ternary.SkylitSlots
open Cycle Lift
set_option maxHeartbeats 11740000
set_option maxRecDepth 11746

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
def marks (X Y : Set n) := total fun w => bit (enclosed X w)*bit (read Y w)

theorem void (X : Set n) : marks X (IbisPrice.nil n)=0 := by
  simp only [marks,TernMeasure.blank,bit,Bool.false_eq_true,ite_false,Nat.mul_zero]
  exact SkylitInside.zero _

theorem smaller (p : Incl X Y) (Z : Set n) : marks X Z≤marks Y Z := by
  apply SkylitInside.mono
  intro w
  apply Nat.mul_le_mul_right
  cases t : enclosed X w with
  | false => exact Nat.zero_le _
  | true => rw [SkylitSum.larger p t]; exact Nat.le_refl _

theorem head (P Q : Set (n+1)) :
    marks P Q=marks (part P 0) (part Q 0)+marks (part P 1) (part Q 1)+
      marks (part P 2) (part Q 2)+marks (core P) (IbisThree.trace Q) := by
  unfold marks
  rw [SkylitInside.branches]
  simp only [enclosed,IbisSettle.fixed,IbisSettle.star]

end Ternary.SkylitSlots
