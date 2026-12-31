import Ternary.IbisStrictLower

/-! An integer obstruction from every supported triangular certificate. -/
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
theorem free (v : Live X) (u : Free (Supported X) A) :
    2^n*(A.length+1)≤2*E X :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (IbisFour.upper u))) (even v)

theorem rankBounds (v : Live X) :
    2^n*(dim X+1)≤2*E X ∧ 2^n*dim X≤2*O X+2^n ∧
    2^n*dim X≤E X+O X ∧ E X+O X≤2^n*rank X :=
  ⟨even v,odd X,total X,IbisProper.combined X⟩

theorem integer {m : Nat} (v : Live X) (h : 2*E X≤m*2^n) :
    dim X+1≤m := by
  have a := Nat.le_trans (even v) h
  rw [Nat.mul_comm m] at a
  exact Nat.le_of_mul_le_mul_left a (Nat.pow_pos (by decide))

end Ternary.IbisStrict
