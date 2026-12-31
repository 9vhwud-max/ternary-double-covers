import Ternary.IbisProperStep

/-! Binary observation rank dominates odd-star weight, and even-star weight off the full cube. -/
namespace Ternary.IbisProper
open Cycle Lift
set_option maxHeartbeats 10970000
set_option maxRecDepth 10976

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
open IbisLimit (Prices)
theorem prices (X : Set n) : Prices X := by
  induction n with
  | zero => exact IbisLimit.start X
  | succ n ih => exact step ih X

theorem oddBound (X : Set n) : 2*O X≤2^n*rank X := (prices X).1

theorem evenBound (h : X≠full n) : 2*E X≤2^n*rank X := (prices X).2 h

theorem combined (X : Set n) : E X+O X≤2^n*rank X := by
  by_cases q : X=full n
  · rw [q,IbisPrice.whole]
    have p := IbisWide.whole n
    omega
  have a := oddBound X
  have b := evenBound q
  omega

end Ternary.IbisProper
