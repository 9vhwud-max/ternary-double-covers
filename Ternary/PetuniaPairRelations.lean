import Ternary.PetuniaThinDiameter

/-! Test whether two columns meet or cross. -/
namespace Ternary.PetuniaPair
open Cycle Lift
set_option maxHeartbeats 22400000
set_option maxRecDepth 22406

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
def Meet (a b : Entry α) := ∃ q, q∈a.arm ∧ q∈b.arm
def Wing (a b : Entry α) := ∃ q, q∈a.arm ∧ q∉b.arm
def Cross (a b : Entry α) := Meet a b ∧ Wing a b ∧ Wing b a
def Free (D : List (Entry α)) := D.Pairwise (fun a b => Apart a.arm b.arm)

theorem meet (w : ¬Apart a.arm b.arm) : Meet a b := by
  apply Classical.byContradiction
  intro z
  exact w (fun q u v => z ⟨q,u,v⟩)

theorem gather (h : a∈D) : ∃ E, D.Perm (a::E) := by
  obtain ⟨E,e⟩ := (List.singleton_sublist.mpr h).exists_perm_append
  exact ⟨E,e⟩

end Ternary.PetuniaPair
