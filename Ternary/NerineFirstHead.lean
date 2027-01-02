import Ternary.NerineFirstNonempty

/-! Separate the newly tested bit from the earlier balanced bits. -/
namespace Ternary.NerineFirst
open Cycle Lift
set_option maxHeartbeats 20960000
set_option maxRecDepth 20966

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
theorem involve (h : Fair X P) (g : ¬Fair X (p::P)) :
    ∃ R, R.Sublist P ∧ Fault X (p::R) := by
  obtain ⟨Q,c,d⟩ := minimal (Nat.le_refl _) g
  rcases List.sublist_cons_iff.mp c with e | ⟨R,rfl,w⟩
  · exact False.elim (d.2 (h _ e))
  exact ⟨R,w,d⟩

end Ternary.NerineFirst
