import Ternary.IbisComplementPartition

/-! The exact odd-star ceiling is one unit short. -/
namespace Ternary.IbisComplement
open Cycle Lift
set_option maxHeartbeats 10910000
set_option maxRecDepth 10916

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
theorem even (X : Set n) :
    2*E X+2*E (comp X)=2^n*2^n+2^n := by
  rw [←Nat.mul_add,(sum X).1,(IbisWide.whole n).1]

theorem odd (X : Set n) :
    2*O X+2*O (comp X)+2^n=2^n*2^n := by
  rw [←Nat.mul_add,(sum X).2,(IbisWide.whole n).2]

theorem cap (X : Set n) : 2*O X+2^n≤2^n*2^n := by
  have t := odd X
  omega

end Ternary.IbisComplement
