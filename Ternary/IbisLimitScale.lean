import Ternary.IbisLimitPrices

/-! Scaling both projection bounds by the common slice size. -/
namespace Ternary.IbisLimit
open Cycle Lift
set_option maxHeartbeats 10940000
set_option maxRecDepth 10946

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
theorem scale (P : Set (n+1)) :
    2^n*rank (part P 0)+2^n*rank (part P 1)+2^n*rank (part P 2)+2^n*rank (trace P)
      ≤2^(n+1)*rank P := by
  have m := Nat.mul_le_mul_left (2^n) (IbisThree.tracePrice P)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ] at m
  exact m

theorem bonus (h : trace P=full n)
    (u : rank (part P 0)+rank (part P 1)+rank (part P 2)+2^n+1≤2*rank P) :
    2^n*rank (part P 0)+2^n*rank (part P 1)+2^n*rank (part P 2)+2^n*rank (trace P)+2^n
      ≤2^(n+1)*rank P := by
  have m := Nat.mul_le_mul_left (2^n) u
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_succ] at m
  rw [h,IbisPrice.whole]
  exact m

end Ternary.IbisLimit
