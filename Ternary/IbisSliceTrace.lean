import Ternary.IbisSliceBoolean

/-! The parity projection is linear and commutes with complementation. -/
namespace Ternary.IbisSlice
open Cycle Lift
set_option maxHeartbeats 10850000
set_option maxRecDepth 10856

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
theorem traceAdd {Q : Set (n+1)} :
    trace (add P Q)=add (trace P) (trace Q) := by
  funext x
  exact (show ∀ a b c d e f : Bool,
    ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f))=((a ^^ b ^^ c) ^^ (d ^^ e ^^ f))
      by decide) (part P 0 x) (part P 1 x) (part P 2 x)
        (part Q 0 x) (part Q 1 x) (part Q 2 x)

theorem traceFull (n : Nat) : trace (full (n+1))=full n := rfl
theorem traceNil (n : Nat) : trace (IbisPrice.nil (n+1))=IbisPrice.nil n := rfl

theorem traceComp (P : Set (n+1)) : trace (comp P)=comp (trace P) := by
  rw [compAdd,traceAdd,traceFull,←compAdd]

theorem compFull (n : Nat) : comp (full n)=IbisPrice.nil n := rfl

theorem compComp (X : Set n) : comp (comp X)=X := by
  funext x; simp [comp]

end Ternary.IbisSlice
