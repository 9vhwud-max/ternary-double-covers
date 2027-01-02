import Ternary.NerineFibreCount

/-! Pass equal multiplicities to every subprojection. -/
namespace Ternary.NerineCommon
open Cycle Lift
set_option maxHeartbeats 21090000
set_option maxRecDepth 21096

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent
open NerineRegion
open NerineBudget
open NerineSift
open NerineBalance
open NerineChild
open NerineSplit
open NerinePaths
open NerineUniform
open NerineSupport
open NerineFault
open NerineFirst
open NerineExtreme
open NerineParity
open NerineBias
open NerineRelation
open NerineCouple
open NerineForced
open NerineExtract
open NerineBasis
open NerineCells
open NerineRealize
open NerineStable
open NerineFibre
def EvenCells (X : List α) (P : List (α → Bool)) :=
  ∀ R, R.Sublist P → ∀ x∈X, ∀ y∈X, (cell X R x).length=(cell X R y).length

theorem even (i : Integral X P) : EvenCells X P := by
  intro R s x a y b
  obtain ⟨n,_,v⟩ := count (sub i s)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    ((v _ a).trans (v _ b).symm)

end Ternary.NerineCommon
