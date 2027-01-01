import Ternary.HemlockMatchCost

/-! Exact cut criterion with arbitrary slack. -/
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
theorem upper (u : Linear U) (v : Linear V) (f : Free V A)
    (e : deg U (off X (scope A)) ≤ d) : Bound U V X d := by
  intro Y t
  have h := remove (U:=U) u Y A
  have b : Incl (off Y (scope A)) (off X (scope A)) := by
    intro z g
    obtain ⟨c,s⟩ := TwinstarMissing.mem.mp g
    exact TwinstarMissing.mem.mpr ⟨t z c,s⟩
  have c := HemlockRate.enlarge (V:=U) u b
  have a : Within Y (A.filter Y) := fun _ i => (List.mem_filter.mp i).2
  have q := HemlockPoint.limited v a (sublist f (List.filter_sublist))
  omega

theorem criterion (u : Linear U) (v : Linear V) :
    Bound U V X d ↔ ∃ A, Within X A ∧ Free V A ∧ deg U (off X (scope A)) ≤ d := by
  constructor
  · exact HemlockStep.extract u v
  rintro ⟨A,_,p,h⟩
  exact upper u v p h

end Ternary.HemlockMatch
