import Ternary.IbisTiltCuts

/-! A rank uncrossing inequality for the actual intersection. -/
namespace Ternary.IbisTilt
open Cycle Lift
set_option maxHeartbeats 11070000
set_option maxRecDepth 11076

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
theorem join (a : Incl X Z) (b : Incl Y Z) : Incl (cup X Y) Z := by
  intro x h
  exact (IbisOrder.test.mp h).elim (a x) (b x)

theorem absorb (h : Incl X Y) : cup X Y=Y := by
  funext x
  cases t : X x with
  | false => simp [cup,t]
  | true => simp [cup,t,h x t]

theorem rankSub (X Y : Set n) : rank (cap X Y)+rank (cup X Y)≤rank X+rank Y := by
  have p : Incl (cap X Y) X := fun _ h => (inside.mp h).1
  have q : Incl (cap X Y) Y := fun _ h => (inside.mp h).2
  simpa only [absorb p,absorb q] using IbisUnion.sub (cap X Y) X Y

theorem dimMono (a : Incl X Y) : dim X≤dim Y := by
  have b : Incl (comp Y) (comp X) := by
    intro z h
    cases u : X z with
    | false => simp [comp,u]
    | true => simp [comp,a z u] at h
  exact Nat.sub_le_sub_left (IbisPrice.mono b) _

end Ternary.IbisTilt
