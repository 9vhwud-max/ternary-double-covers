import Ternary.PetuniaPairExtract

/-! Slimness depends only on occurrences. -/
namespace Ternary.PetuniaContext
open Cycle Lift
set_option maxHeartbeats 22410000
set_option maxRecDepth 22416

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaThin
open PetuniaPair
theorem reorder (h : Slim D) (e : D.Perm E) : Slim E := by
  constructor
  · intro q
    unfold arms
    rw [←(e.filter (fun d => has d.arm q)).length_eq]
    exact h.row _
  intro q r
  unfold splits
  rw [←(e.filter (fun d => has d.arm q != has d.arm r)).length_eq]
  exact h.dist _ _

def Near (a b : Entry α) (D : List (Entry α)) := Slim (a::b::D) ∧ Meet a b
theorem exchange (h : Near a b D) : Near b a D := by
  obtain ⟨q,u,v⟩ := h.2
  exact ⟨reorder h.1 (.swap _ _ _),q,v,u⟩

end Ternary.PetuniaContext
