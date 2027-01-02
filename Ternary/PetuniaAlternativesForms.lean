import Ternary.PetuniaTripleShape

/-! A disjoint family, a complemented star, or a small crossing exception. -/
namespace Ternary.PetuniaAlternatives
open Cycle Lift
set_option maxHeartbeats 22500000
set_option maxRecDepth 22506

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
open PetuniaTriple
def Exception (D : List (Entry α)) :=
  (∃ a b E, D.Perm (a::b::E) ∧ Cross a b ∧ Blank E) ∨
  ∃ a b c E, D.Perm (a::b::c::E) ∧ Triangle a b c ∧ Blank E

theorem forms (h : Slim D) : Fan D ∨ Exception D := by
  rcases star h with u | ⟨a,b,E,v,w,t⟩
  · exact Or.inl u
  rcases shape w t with x | ⟨c,F,y,z,g⟩
  · exact Or.inr (Or.inl ⟨a,b,E,v,t,x⟩)
  exact Or.inr (Or.inr ⟨a,b,c,F,v.trans ((y.cons b).cons a),z,g⟩)

end Ternary.PetuniaAlternatives
