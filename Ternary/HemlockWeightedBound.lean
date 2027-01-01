import Ternary.HemlockLinearPivot

/-! Every mask obeys every local inequality. -/
namespace Ternary.HemlockWeighted
open Cycle Lift
set_option maxHeartbeats 12920000
set_option maxRecDepth 12926

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
open HemlockTight (Bound Tight Positive)
open HemlockCross (Good)
open HemlockBounds (Common)
open HemlockRead (dot)
open HemlockPair (silent)
theorem cost (u : Linear U) {V : Set n → Prop} (v : Linear V)
    (A : List (Pt n)) (Y : Set n) :
    deg U Y ≤ rate V Y + deg (silent U V A) Y := by
  by_cases h : 0 < rate V Y
  · obtain ⟨x,t,G,g,q⟩ := HemlockRate.peak v h
    have z := HemlockLift.shift (V:=V) v (x:=x) ⟨G,g,q⟩ Y
    have a : cup Y (site x)=Y := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [IbisOrder.test,IbisCases.atSite]
      exact ⟨fun p => p.elim id (fun r => r.symm ▸ t), Or.inl⟩
    rw [a] at z
    have dec : rate (reduceAt V x) Y < rate V Y := by omega
    have f := cost (V:=reduceAt V x) u (TraceList.reduced (U:=V) v x) A Y
    have r := HemlockLinear.one (U:=silent U (reduceAt V x) A)
      (φ:=fun F => dot A F G) (HemlockPair.linear u _ _)
      (fun H I => HemlockRead.add A H I G) Y
    rw [←HemlockLinear.pivot v g q] at r
    omega
  have s : ∀ F, onSet U Y F → onSet (silent U V A) Y F := by
    intro F e
    refine ⟨⟨e.1,?_⟩,e.2⟩
    intro G g
    apply HemlockRead.apart
    intro x a
    cases t : G x with
    | false => rfl
    | true =>
      have i : Incl (site x) Y := fun z k => (IbisCases.atSite.mp k).symm ▸ e.2 _ a
      have l := HemlockRate.mono (V:=V) v i
      rw [HemlockResidue.live (V:=V) v ⟨G,g,t⟩] at l
      omega
  obtain ⟨B,p,_,b⟩ := TwinstarCode.exactSize U Y
  have r := TwinstarField.upper (V:=silent U V A) (HemlockPair.linear u _ _)
    (TwinstarField.enlarge s p)
  omega
termination_by rate V Y
decreasing_by exact dec

end Ternary.HemlockWeighted
