import Ternary.HemlockLinearLoss

/-! Extending the test space by one pivot. -/
namespace Ternary.HemlockLinear
open Cycle Lift
set_option maxHeartbeats 12910000
set_option maxRecDepth 12916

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
theorem pivot (v : Linear V) (g : V G) (t : G x=true)
    (U : Set n → Prop) (A : List (Pt n)) :
    silent U V A = check (silent U (reduceAt V x) A) (fun F => dot A F G) := by
  funext F
  apply propext
  constructor
  · rintro ⟨f,b⟩
    exact ⟨⟨f,fun H h => b H h.1⟩,b _ g⟩
  rintro ⟨⟨f,b⟩,a⟩
  refine ⟨f,?_⟩
  intro H h
  cases c : H x with
  | false => exact b H ⟨h,c⟩
  | true =>
    have k : reduceAt V x (fun z => H z ^^ G z) :=
      ⟨v h g,by change (H x ^^ G x)=false; rw [c,t]; rfl⟩
    have r := b _ k
    change dot A F G=false at a
    rw [HemlockRead.right,a] at r
    simpa using r

end Ternary.HemlockLinear
