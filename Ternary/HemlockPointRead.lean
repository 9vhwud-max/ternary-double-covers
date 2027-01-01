import Ternary.HemlockPointFree

/-! An independent basis for any visible restriction. -/
namespace Ternary.HemlockPoint
open Cycle Lift
set_option maxHeartbeats 12790000
set_option maxRecDepth 12796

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
theorem covered (v : Linear V) (t : Reads V X A) : rate V X ≤ A.length := by
  obtain ⟨B,_,p,e⟩ := TwinstarCode.exactSize V (comp X)
  have s : Total (onSet V (full n)) (B++A) := by
    intro F f q
    have a := t _ f.1 (fun z h => q z (List.mem_append.mpr (Or.inr h)))
    apply p F _ (fun z h => q z (List.mem_append.mpr (Or.inl h)))
    refine ⟨f.1,?_⟩
    intro z h
    cases l : X z with
    | false => simp [comp,l]
    | true =>
      have b := a z l
      rw [b] at h; contradiction
  have r := TwinstarField.lower v s
  rw [List.length_append,e] at r
  unfold rate
  omega

theorem basis (v : Linear V) (X : Set n) :
    ∃ A, Within X A ∧ Free V A ∧ Reads V X A ∧ A.length=rate V X := by
  obtain ⟨A,h,k,s⟩ := TraceLone.prune V (points X)
  have b : Within X A := fun x a => IbisRegion.mem.mp (k x a)
  have t : Reads V X A := fun F f q x u => s F f q x (IbisRegion.mem.mpr u)
  exact ⟨A,b,h,t,Nat.le_antisymm (limited v b h) (covered v t)⟩

end Ternary.HemlockPoint
