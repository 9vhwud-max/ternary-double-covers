import Ternary.IbisMinimumNonempty

/-! Only the whole cube can exceed the even-star threshold. -/
namespace Ternary.IbisMinimum
open Cycle Lift
set_option maxHeartbeats 10930000
set_option maxRecDepth 10936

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
theorem proper (u : X≠full n) : 2*E X≤2^n*2^n := by
  have p := (minimum (IbisNonzero.complement u)).2
  have k := IbisComplement.even X
  omega

theorem boundary (u : 2^n*2^n<2*E X) : X=full n :=
  Classical.byContradiction fun v => Nat.not_le_of_lt u (proper v)

end Ternary.IbisMinimum
