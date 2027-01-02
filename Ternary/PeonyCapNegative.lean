import Ternary.PeonyCapTruth

/-! All residual comparison rules have negative sign. -/
namespace Ternary.PeonyCap
open Cycle Lift
set_option maxHeartbeats 22230000
set_option maxRecDepth 22236

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
theorem negative (h : Model X p R B D) (a : d∈D) : d.sign=false := by
  obtain ⟨x,e,v⟩ := realize h.1.fair h.1.safe.pos (fun _ => true)
  have b := balance h e
  have r : code R x=true := truth (fun _ w => v _ (List.mem_append_left _ w))
  rw [h.1.pivot _ e,r,no_fail v] at b
  have c : active D x=[] := List.eq_nil_of_length_eq_zero (by
    simp only [Bool.toNat_true,List.length_nil] at b;omega)
  obtain ⟨g,t,u⟩ := h.2 d a
  have l := u x e
  rw [truth (fun q w => v q ((g.append t).subset w))] at l
  cases f : d.sign
  · rfl
  have y : d∈active D x := List.mem_filter.mpr ⟨a,by rw [l,f];rfl⟩
  rw [c] at y
  simp at y

end Ternary.PeonyCap
