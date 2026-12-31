import Ternary.IbisFourExtrema

/-! Even-star weight pays one more than the entire supported dimension. -/
namespace Ternary.IbisStrict
open Cycle Lift
set_option maxHeartbeats 10990000
set_option maxRecDepth 10996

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
open IbisFour (dim Supported)
theorem dual (X : Set n) : 2^n*dim X+2^n*rank (comp X)=2^n*2^n := by
  rw [←Nat.mul_add,IbisFour.balance]

theorem even (p : Live X) : 2^n*(dim X+1)≤2*E X := by
  have c : comp X≠full n := by
    intro e
    exact p (by rw [←IbisSlice.compComp X,e,IbisSlice.compFull])
  have h := IbisProper.evenBound c
  have u := dual X
  have v := IbisComplement.even X
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem odd (X : Set n) : 2^n*dim X≤2*O X+2^n := by
  have t := IbisProper.oddBound (comp X)
  have u := dual X
  have v := IbisComplement.odd X
  omega

theorem total (X : Set n) : 2^n*dim X≤E X+O X := by
  have t := IbisProper.combined (comp X)
  have u := dual X
  have c := IbisComplement.even X
  have f := IbisComplement.odd X
  omega

end Ternary.IbisStrict
