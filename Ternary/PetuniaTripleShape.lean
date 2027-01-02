import Ternary.PetuniaTripleArcs

/-! An intersecting pair with two wings forces one of two shapes. -/
namespace Ternary.PetuniaTriple
open Cycle Lift
set_option maxHeartbeats 22490000
set_option maxRecDepth 22496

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
open PetuniaContext
open PetuniaBase
open PetuniaPairing
open PetuniaResidue
open PetuniaApart
open PetuniaCenter
open PetuniaSwitch
open PetuniaLock
def Triangle (a b c : Entry α) :=
  Cross a b ∧ Cross a c ∧ Cross b c ∧ Difference a b c

theorem shape (h : Near a b D) (t : Cross a b) :
    Blank D ∨ ∃ c E, D.Perm (c::E) ∧ Triangle a b c ∧ Blank E := by
  by_cases w : Blank D
  · exact Or.inl w
  have i : ∃ c∈D, c.arm≠[] := by
    apply Classical.byContradiction
    intro z
    exact w (fun d m => Classical.byContradiction (fun v => z ⟨d,m,v⟩))
  obtain ⟨c,j,k⟩ := i
  obtain ⟨E,v⟩ := gather j
  have u := both h t j k
  obtain ⟨r,s⟩ := arcs h t j u
  have g : Near a b (c::E) := ⟨reorder h.1 ((v.cons b).cons a),h.2⟩
  exact Or.inr ⟨c,E,v,⟨t,r,s,pattern h j u⟩,remaining g u⟩

end Ternary.PetuniaTriple
