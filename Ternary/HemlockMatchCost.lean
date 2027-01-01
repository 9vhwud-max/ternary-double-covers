import Ternary.HemlockStepExtract

/-! Bounding the degrees of freedom eliminated inside a region. -/
namespace Ternary.HemlockMatch
open Cycle Lift
set_option maxHeartbeats 12850000
set_option maxRecDepth 12856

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
theorem sublist (p : Free V A) (s : B.Sublist A) : Free V B := by
  induction s with
  | slnil => exact p
  | cons _ _ ih => exact ih p.2
  | cons_cons _ a ih =>
    obtain ⟨⟨F,h,r,t⟩,q⟩ := p
    exact ⟨⟨F,h,r,fun x l => t x (a.subset l)⟩, ih q⟩

theorem remove (u : Linear U) (Y : Set n) (A : List (Pt n)) :
    deg U Y ≤ deg U (off Y (scope A)) + (A.filter Y).length := by
  apply TwinstarRegion.charge u
  rintro F ⟨p,s⟩ h
  refine ⟨p,IbisTilt.both s ?_⟩
  intro z t
  cases e : scope A z with
  | false => simp [comp,e]
  | true =>
    have j := h z (List.mem_filter.mpr ⟨IbisCases.mem.mp e,s z t⟩)
    rw [j] at t; contradiction

end Ternary.HemlockMatch
