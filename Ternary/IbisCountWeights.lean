import Ternary.IbisCountUnique

/-! The recursion counts actual odd intersections by star parity. -/
namespace Ternary.IbisCount
open Cycle Lift
set_option maxHeartbeats 10890000
set_option maxRecDepth 10896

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
theorem actual (d : Bool) (X : Set n) :
    IbisWindow.cost d X (windows n)=wt d X := by
  induction n generalizing d with
  | zero =>
    change (if (false == d) && X IbisWide.origin then 1 else 0)+0=
      (if X IbisWide.origin && !d then 1 else 0)
    cases d <;> cases X IbisWide.origin <;> rfl
  | succ n ih =>
    rw [windows,IbisWindow.append,IbisWindow.append,IbisWindow.append,
      IbisWindow.fixed,IbisWindow.fixed,IbisWindow.fixed,IbisWindow.star,
      ih,ih,ih,ih,wt]

theorem even (X : Set n) : IbisWindow.cost false X (windows n)=E X := actual _ _
theorem odd (X : Set n) : IbisWindow.cost true X (windows n)=O X := actual _ _

end Ternary.IbisCount
