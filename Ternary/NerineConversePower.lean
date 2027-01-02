import Ternary.NerineDimensionFactor

/-! Nonempty positive intersections have a power of two as normalized count. -/
namespace Ternary.NerineConverse
open Cycle Lift
set_option maxHeartbeats 21110000
set_option maxRecDepth 21116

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
open NerineCommon
open NerineDimension
theorem power (h : EvenCells X P) (a : x∈keep X P) :
    ∃ k≤P.length, bill X P=2^k * X.length := by
  induction P generalizing X with
  | nil => exact ⟨0,Nat.le_refl _,by simp [zero]⟩
  | cons p P ih =>
    rw [step] at a
    obtain ⟨k,e,v⟩ := ih (restrict_positive h) a
    obtain ⟨b,c⟩ := List.mem_filter.mp (mem.mp a).1
    rw [next,v,List.length_cons]
    rcases factor h b c with t | t
    · exact ⟨k+1,by omega,by rw [t,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]⟩
    exact ⟨k,by omega,by rw [t,←Nat.mul_assoc,Nat.mul_comm 2, Nat.mul_assoc]⟩

end Ternary.NerineConverse
