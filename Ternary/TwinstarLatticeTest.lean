import Ternary.TwinstarLatticeSupply

/-! Characterize representative observations for arbitrary subcodes. -/
namespace Ternary.TwinstarLattice
open Cycle Lift
set_option maxHeartbeats 12060000
set_option maxRecDepth 12066

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
open TwinstarGraph (Every Rooted)
open TraceList (Linear)
variable {V J : Set n → Prop} {F G : Set n}
open TwinstarCode (deg onSet)
open TwinstarExtend (Fits Short)
theorem pay (p : Picks L A) (Y : Set n) : (A.filter Y).length≤price L Y := by
  induction p with
  | empty => exact Nat.le_refl _
  | pass _ ih =>
    rw [TwinstarExtend.priceStep]
    omega
  | @choose g L A x h _ ih =>
    rw [TwinstarExtend.priceStep,List.filter_cons]
    cases t : Y x with
    | false => simp only [Bool.false_eq_true,ite_false]; omega
    | true =>
      have e : meets Y g=true := IbisSum.contact.mpr ⟨x,t,h⟩
      simp only [e,ite_true,List.length_cons]
      omega

theorem restrict (t : Total (onSet V X) A) (v : Incl Y X) :
    Total (onSet V Y) (A.filter Y) := by
  intro F p q
  apply t F (TwinstarCode.mono v p)
  intro x b
  cases e : Y x with
  | true => exact q x (List.mem_filter.mpr ⟨b,e⟩)
  | false => exact TwinstarField.vanish p e

theorem criterion (v : Linear V) :
    Fits V X L ↔ ∃ A, Picks L A ∧ Total (onSet V X) A := by
  refine ⟨supply v,?_⟩
  rintro ⟨A,p,t⟩ Y u
  exact Nat.le_trans (TwinstarField.lower v (restrict t u)) (pay p Y)

end Ternary.TwinstarLattice
