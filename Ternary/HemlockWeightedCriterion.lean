import Ternary.HemlockWeightedBound

/-! Exact weighted-pairing criterion. -/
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
theorem necessity (u : Linear U) (v : Linear V)
    (a : deg (silent U V A) X ≤ d) : Bound U V X d := by
  intro Y i
  have q := cost (U:=U) (V:=V) u v A Y
  have s := HemlockRate.enlarge (V:=silent U V A) (HemlockPair.linear u _ _) i
  omega

theorem principle (u : Linear U) (v : Linear V) :
    Bound U V X d ↔ ∃ A, deg (silent U V A) X ≤ d := by
  constructor
  · intro b
    obtain ⟨A,_,_,s⟩ := HemlockPair.certified u v b
    exact ⟨A,s⟩
  rintro ⟨A,s⟩
  exact necessity u v s

end Ternary.HemlockWeighted
