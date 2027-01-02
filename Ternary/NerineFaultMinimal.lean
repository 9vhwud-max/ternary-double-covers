import Ternary.NerineFaultWitness

/-! Choose a shortest failing sublist of tests. -/
namespace Ternary.NerineFault
open Cycle Lift
set_option maxHeartbeats 20950000
set_option maxRecDepth 20956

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
theorem minimal (u : P.length≤n) (h : ¬Fair X P) :
    ∃ Q, Q.Sublist P ∧ Fault X Q := by
  induction n generalizing P with
  | zero =>
    have b : P=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact False.elim (h (b ▸ empty X))
  | succ n ih =>
    by_cases a : Strict X P
    · refine ⟨P,.refl _,a,?_⟩
      intro b
      apply h
      intro S e
      rcases Nat.eq_or_lt_of_le e.length_le with t | t
      · rw [e.eq_of_length t,b]
      exact a S e t
    · have t : ∃ R, R.Sublist P ∧ R.length<P.length ∧ bill X R≠X.length := by
        apply Classical.byContradiction
        intro z
        exact a (fun R e l => Classical.byContradiction (fun v => z ⟨R,e,l,v⟩))
      obtain ⟨R,e,l,v⟩ := t
      obtain ⟨Q,c,d⟩ := ih (P:=R) (by omega) (fun f => v (f _ (.refl _)))
      exact ⟨Q,c.trans e,d⟩

end Ternary.NerineFault
