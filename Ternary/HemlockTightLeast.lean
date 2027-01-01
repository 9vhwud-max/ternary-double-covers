import Ternary.HemlockTightUncross

/-! Positive minimal equality sets. -/
namespace Ternary.HemlockTight
open Cycle Lift
set_option maxHeartbeats 12820000
set_option maxRecDepth 12826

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
theorem minimal {Y : Set n} (p : Positive U V X d Y) :
    ∃ Z, Positive U V X d Z ∧ ∀ W, less W Z → ¬Positive U V X d W := by
  by_cases h : ∀ W, less W Y → ¬Positive U V X d W
  · exact ⟨Y,p,h⟩
  have a : ∃ W, less W Y ∧ Positive U V X d W := by
    apply Classical.byContradiction
    intro f
    exact h fun W t s => f ⟨W,t,s⟩
  obtain ⟨W,t,q⟩ := a
  exact minimal (Y:=W) q
termination_by (points Y).length
decreasing_by exact TwinstarMissing.smaller t

theorem capZero (u : Linear U) (v : Linear V) (b : Bound U V X d)
    (p : Positive U V X d Z) (m : ∀ W, less W Z → ¬Positive U V X d W)
    (a : Z x=true) (t : Tight U V X d Y) (e : Y x=false) :
    rate V (cap Y Z) = 0 := by
  have s : less (cap Y Z) Z :=
    ⟨fun _ h => (IbisTilt.inside.mp h).2,x,a,by simp [IbisTilt.cap,e]⟩
  have h := (split u v b t p.1).1
  exact Nat.eq_zero_of_not_pos fun i => m _ s ⟨h,i⟩

end Ternary.HemlockTight
