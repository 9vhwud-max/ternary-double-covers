import Ternary.IbisPointDual

/-! A point basis chosen from distinct box occurrences. -/
namespace Ternary.IbisPoint
open Cycle Lift
set_option maxHeartbeats 11130000
set_option maxRecDepth 11136

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
open IbisTilt (Incl cap)
open IbisMasks (mask fee score)
open IbisCriterion (Gate Bad)
open IbisCases (site scope Picks)
def Selection (X : Set n) (L : List (Box n)) (A : List (Pt n)) :=
  Picks L A ∧ Free (Supported X) A ∧ Total (Supported X) A ∧ A.length=dim X

theorem basis : Test X L ↔ ∃ A, Selection X L A := by
  rw [←dual,IbisEqual.criterion]
  constructor
  · rintro ⟨A,p,h⟩
    have e := Nat.le_antisymm (IbisPrice.cap _) h
    exact IbisSharp.thin p (IbisSharp.determine.mp e)
  rintro ⟨A,p,_,t,_⟩
  exact ⟨A,p,Nat.le_of_eq (IbisSharp.determine.mpr t).symm⟩

theorem count (p : Picks L A) : A.length≤L.length := by
  induction p with
  | empty => exact Nat.le_refl _
  | pass _ ih => exact Nat.le.step ih
  | choose _ _ ih => exact Nat.succ_le_succ ih

theorem size (p : Selection X L A) : dim X≤L.length := by
  rw [←p.2.2.2]
  exact count p.1

theorem unconditioned : dim (full n)=2^n := by
  rw [dim,IbisSlice.compFull,IbisPrice.void,Nat.sub_zero]

end Ternary.IbisPoint
