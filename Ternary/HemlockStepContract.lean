import Ternary.HemlockCrossSelect

/-! The same deficiency survives a matched contraction. -/
namespace Ternary.HemlockStep
open Cycle Lift
set_option maxHeartbeats 12840000
set_option maxRecDepth 12846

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
theorem keep (v : Linear V) (b : Bound U V X d) (a : Good U V X d x) :
    Bound U (reduceAt V x) (off X (site x)) d := by
  intro Y j
  have e : Y x=false := by
    cases h : Y x with
    | false => rfl
    | true =>
      have m := (TwinstarMissing.mem.mp (j _ h)).2
      rw [IbisCases.atSite.mpr (show x=x from rfl)] at m; contradiction
  have i := IbisTilt.trans j (TwinstarMissing.left _ _)
  have c := b Y i
  have f := HemlockLift.shift v a.2.1 Y
  have g := HemlockRate.mono (V:=V) v (IbisTilt.left Y (site x))
  by_cases r : deg U Y = rate V Y + d
  · have t := a.2.2 Y ⟨i,r⟩ e
    omega
  omega

end Ternary.HemlockStep
