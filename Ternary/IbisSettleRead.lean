import Ternary.IbisSettleWindows

/-! The odd hit on a star is exactly the hit of the projected parity region. -/
namespace Ternary.IbisSettle
open Cycle Lift
set_option maxHeartbeats 10870000
set_option maxRecDepth 10876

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
theorem linear (X Y : Set n) (w : Win n) :
    read (IbisSlice.add X Y) w=(read X w ^^ read Y w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | some a => exact ih (part X a) (part Y a) w
    | none =>
      change (read (part (IbisSlice.add X Y) 0) w ^^ read (part (IbisSlice.add X Y) 1) w ^^
        read (part (IbisSlice.add X Y) 2) w)=
        ((read (part X 0) w ^^ read (part X 1) w ^^ read (part X 2) w) ^^
        (read (part Y 0) w ^^ read (part Y 1) w ^^ read (part Y 2) w))
      simp only [IbisSlice.partAdd,ih]
      exact (show ∀ a b c d e f : Bool,
        ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f))=((a ^^ b ^^ c) ^^ (d ^^ e ^^ f))
        by decide) _ _ _ _ _ _

theorem star (P : Set (n+1)) (w : Win n) : read P (none,w)=read (trace P) w := by
  change _=read (IbisSlice.add (IbisSlice.add (part P 0) (part P 1)) (part P 2)) w
  rw [linear,linear]
  rfl

end Ternary.IbisSettle
