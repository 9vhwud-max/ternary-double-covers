import Ternary.HemlockPointRead

/-! The cost of a single active reading. -/
namespace Ternary.HemlockResidue
open Cycle Lift
set_option maxHeartbeats 12800000
set_option maxRecDepth 12806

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
theorem one (v : Linear V) (x : Pt n) : rate V (site x) ≤ 1 := by
  apply HemlockPoint.covered (A:=[x]) v
  intro F _ a z h
  rw [IbisCases.atSite.mp h]
  exact a x (by simp)

theorem live (v : Linear V) (p : ∃ F, V F ∧ F x=true) : rate V (site x)=1 := by
  obtain ⟨F,f,u⟩ := p
  have b : Within (site x) [x] := by
    intro y h
    exact IbisCases.atSite.mpr (List.mem_singleton.mp h)
  have t : Free V [x] := ⟨⟨F,f,u,by simp [Null]⟩,True.intro⟩
  exact Nat.le_antisymm (one v _) (HemlockPoint.limited v b t)

theorem step (v : Linear V) (X : Set n) (x : Pt n) :
    rate V (cup X (site x)) ≤ rate V X+1 := by
  have c := HemlockRate.sub (V:=V) v X (site x)
  have h := one (V:=V) v x
  omega

end Ternary.HemlockResidue
