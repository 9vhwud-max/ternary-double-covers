import Ternary.IbisCountWeights

/-! An entire window has odd size and sees exactly one of two complementary odd traces. -/
namespace Ternary.IbisParity
open Cycle Lift
set_option maxHeartbeats 10900000
set_option maxRecDepth 10906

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
theorem fullHit (w : Win n) : IbisSettle.read (full n) w=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w
    cases a with
    | none =>
      change IbisSettle.read (full (n+1)) (none,w)=true
      rw [IbisSettle.star,IbisSlice.traceFull]
      exact ih _
    | some a => exact ih w

theorem complementary (X : Set n) (w : Win n) :
    IbisSettle.read (comp X) w=(!IbisSettle.read X w) := by
  rw [IbisSlice.compAdd,IbisSettle.linear,fullHit]
  simp

theorem hitBound (b : Bool) (X Y : Set n) (w : Win n) :
    IbisWindow.charge b (IbisSlice.add X Y) w ≤
    IbisWindow.charge b X w + IbisWindow.charge b Y w := by
  simp only [IbisWindow.charge,IbisSettle.linear]
  cases IbisSettle.read X w <;> cases IbisSettle.read Y w <;>
    cases oddStars w <;> cases b <;> decide

end Ternary.IbisParity
