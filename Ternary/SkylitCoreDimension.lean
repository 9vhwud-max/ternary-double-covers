import Ternary.SkylitCoreCommon

/-! A four-way dimension inequality dual to the union inequality on observation ranks. -/
namespace Ternary.SkylitCore
open Cycle Lift
set_option maxHeartbeats 11660000
set_option maxRecDepth 11666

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
theorem four (P : Set (n+1)) :
    2*dim P≤dim (part P 0)+dim (part P 1)+dim (part P 2)+dim (core P) := by
  have e := IbisThree.spreadPrice (comp P)
  rw [←dual,IbisSlice.partComp,IbisSlice.partComp,IbisSlice.partComp] at e
  have p := IbisFour.balance P
  rw [Nat.pow_succ] at p
  have u := IbisFour.balance (part P 0)
  have v := IbisFour.balance (part P 1)
  have w := IbisFour.balance (part P 2)
  have z := IbisFour.balance (core P)
  omega

theorem two (P : Set (n+1)) : dim P≤dim (part P 0)+dim (part P 1) := by
  have e := (IbisThree.pairs (comp P)).1
  rw [IbisSlice.partComp,IbisSlice.partComp] at e
  have p := IbisFour.balance P
  rw [Nat.pow_succ] at p
  have u := IbisFour.balance (part P 0)
  have v := IbisFour.balance (part P 1)
  omega

end Ternary.SkylitCore
