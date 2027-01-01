import Ternary.IbisStrictIntegral

/-! Actual Boolean indicators of all proper boxes. -/
namespace Ternary.IbisBound
open Cycle Lift
set_option maxHeartbeats 11000000
set_option maxRecDepth 11006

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
def sig (g : Box n) : Set n := fun x => decide (hit g (point x)=1)

theorem test : sig g x=true ↔ hit g (point x)=1 := by simp [sig]

theorem pairTest : sig (pair x) y=true ↔ TraceLine.Hit x y :=
  test.trans TracePoint.iffHit.symm

theorem head (s : Side) (g : Box n) (a : Fin 3) (x : Pt n) :
    hit (d:=n+1) (s,g) (point (grow a x))=s.hit a*hit g (point x) := by
  change s.hit (grow a x 0) * hit g (point fun i : Fin n => grow a x i.succ)=_
  simp

end Ternary.IbisBound
