import Ternary.IbisMinimumProper

/-! The proposed rank estimates and their endpoints. -/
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
def Prices (X : Set n) :=
  (2*O X≤2^n*rank X) ∧ (X≠full n → 2*E X≤2^n*rank X)

theorem start (X : Set 0) : Prices X := by
  have s : X=full 0 ∨ X=IbisPrice.nil 0 := by
    cases m : X IbisWide.origin with
    | false =>
      right; funext x; rw [TraceRing.base x]; exact m
    | true =>
      left; funext x; rw [TraceRing.base x]; exact m
  rcases s with rfl|rfl
  · exact ⟨Nat.zero_le _,fun t => False.elim (t rfl)⟩
  exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem total (X : Set n) (p : Prices X) :
    2*E X≤2^n*rank X+2^n := by
  by_cases a : X=full n
  · rw [a,IbisPrice.whole,(IbisWide.whole n).1]; exact Nat.le_refl _
  exact Nat.le_trans (p.2 a) (Nat.le_add_right _ _)

theorem saved (X : Set n) (a : rank X=2^n) :
    2*O X+2^n≤2^n*rank X := by
  rw [a]; exact IbisComplement.cap _

end Ternary.IbisLimit
