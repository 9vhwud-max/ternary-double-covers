import Ternary.HemlockTightLeast

/-! Strict rank growth outside another tight region. -/
namespace Ternary.HemlockCross
open Cycle Lift
set_option maxHeartbeats 12830000
set_option maxRecDepth 12836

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
theorem charge (v : Linear V) (t : Z x=true) (a : ∃ F, V F ∧ F x=true)
    (z : rate V (cap Y Z)=0)
    (s : rate V (cap Y Z) + rate V (cup Y Z) = rate V Y + rate V Z) :
    rate V Y < rate V (cup Y (site x)) := by
  have i : Incl (site x) Z := by
    intro y h
    rwa [IbisCases.atSite.mp h]
  have f := HemlockRate.mono (V:=V) v (IbisTilt.both (IbisTilt.right Y (site x)) i)
  have g := HemlockRate.mono (V:=V) v (IbisTilt.join
    (IbisTilt.trans (IbisTilt.left Y (site x)) (IbisTilt.left (cup Y (site x)) Z))
    (IbisTilt.right (cup Y (site x)) Z))
  have h := HemlockRate.sub (V:=V) v (cup Y (site x)) Z
  rw [HemlockResidue.live v a] at f
  omega

end Ternary.HemlockCross
