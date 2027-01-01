import Ternary.IbisCylinderSeparation

/-! Tally the actual marks of a list on a window. -/
namespace Ternary.IbisPartition
open Cycle Lift
set_option maxHeartbeats 11060000
set_option maxRecDepth 11066

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
open IbisFour (dim Supported)

open TracePoint (point pair)
variable {g q : Box n} {L M : List (Box n)}
open IbisBound (sig)
open TraceStar (Loose)
open IbisWhole (shade)
def marks (L : List (Box n)) (w : Win n) :=
  (L.map fun b => if read (sig b) w then 1 else 0).sum

theorem markCount {w : Win n}
    (e : E (shade L)+O (shade L)=L.length*2^n) :
    marks L w=if read (shade L) w then 1 else 0 := by
  induction L with
  | nil =>
    have h : read (shade ([] : List (Box n))) w=false := by
      rw [IbisWhole.zero,←IbisSlice.compFull,IbisParity.complementary,IbisParity.fullHit]; rfl
    rw [h]; rfl
  | cons g L ih =>
    have v := ih (IbisProjection.tailCost e)
    change (if read (sig g) w then 1 else 0)+marks L w=_
    rw [v,IbisWhole.cons,IbisSettle.linear]
    cases t : read (sig g) w with
    | false => simp
    | true => rw [IbisCylinder.peel e t]; rfl

theorem sparse (e : dim (shade L)=L.length) (w : Win n) : marks L w≤1 := by
  rw [markCount (IbisProjection.exactWeight e)]
  split <;> decide

end Ternary.IbisPartition
