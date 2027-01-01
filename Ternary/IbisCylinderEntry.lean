import Ternary.IbisProjectionEquality

/-! A shared mark causes a strict two-unit loss in the window sum. -/
namespace Ternary.IbisCylinder
open Cycle Lift
set_option maxHeartbeats 11050000
set_option maxRecDepth 11056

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
open IbisBound (sig)
open TraceStar (Loose)
open IbisWhole (shade)
def bills (X : Set n) (B : List (Win n)) :=
  (B.map fun w => if read X w then 1 else 0).sum

theorem split (X : Set n) (B : List (Win n)) :
    bills X B=IbisWindow.cost false X B+IbisWindow.cost true X B := by
  induction B with
  | nil => rfl
  | cons w B ih =>
    change (if read X w then 1 else 0)+bills X B=
      IbisWindow.charge false X w+IbisWindow.cost false X B+
        (IbisWindow.charge true X w+IbisWindow.cost true X B)
    rw [ih]
    unfold IbisWindow.charge
    cases read X w <;> cases oddStars w <;> simp <;> omega

theorem total (X : Set n) : bills X (windows n)=E X+O X := by
  rw [split,IbisCount.even,IbisCount.odd]

def both (X Y : Set n) (B : List (Win n)) :=
  (B.map fun w => if read X w && read Y w then 1 else 0).sum

theorem account (X Y : Set n) (B : List (Win n)) :
    bills (IbisSlice.add X Y) B + 2*both X Y B=bills X B+bills Y B := by
  induction B with
  | nil => rfl
  | cons w B ih =>
    change (if read (IbisSlice.add X Y) w then 1 else 0)+bills (IbisSlice.add X Y) B+
      2*((if read X w && read Y w then 1 else 0)+both X Y B)=
      (if read X w then 1 else 0)+bills X B+((if read Y w then 1 else 0)+bills Y B)
    rw [IbisSettle.linear]
    cases read X w <;> cases read Y w <;> simp <;> omega

end Ternary.IbisCylinder
