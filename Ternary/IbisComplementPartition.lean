import Ternary.IbisParitySum

/-! The two weights add on complementary regions. -/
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
theorem sum (X : Set n) :
    E X+E (comp X)=E (full n) ∧ O X+O (comp X)=O (full n) := by
  induction n with
  | zero =>
    rw [(IbisWide.base X).1,(IbisWide.base (comp X)).1]
    exact ⟨(show ∀ b : Bool, (if b then 1 else 0)+(if !b then 1 else 0)=1
      by decide) _,by rw [(IbisWide.base X).2,(IbisWide.base (comp X)).2]; rfl⟩
  | succ n ih =>
    have a := ih (part X 0)
    have b := ih (part X 1)
    have c := ih (part X 2)
    have t := ih (trace X)
    rw [IbisWide.even,IbisWide.even (comp X),IbisWide.even (full (n+1)),
        IbisWide.odd,IbisWide.odd (comp X),IbisWide.odd (full (n+1))]
    simp only [IbisSlice.partComp,IbisSlice.partFull,IbisSlice.traceComp,IbisSlice.traceFull]
    omega

end Ternary.IbisComplement
