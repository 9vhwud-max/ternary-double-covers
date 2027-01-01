import Ternary.HemlockBoundsSharp

/-! Simultaneous witnesses for the two optima. -/
namespace Ternary.HemlockBounds
open Cycle Lift
set_option maxHeartbeats 12880000
set_option maxRecDepth 12886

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
theorem optimum (u : Linear U) (v : Linear V) (X : Set n) :
    ∃ A Y, Common U V X A ∧ Incl Y X ∧
      deg U Y + A.length = rate V Y + deg U X := by
  have e : ∃ d, Bound U V X d := by
    refine ⟨deg U X,fun Y t => ?_⟩
    have k := HemlockRate.enlarge (V:=U) u t
    omega
  obtain ⟨i,a⟩ := e
  obtain ⟨d,h,minimal⟩ := least (P:=Bound U V X) a
  obtain ⟨A,p,k⟩ := (sharp u v).mp h
  have w := HemlockMeasure.exactCount u p.1
  by_cases l : 0 < d
  · have b : ∃ Y, Incl Y X ∧ rate V Y+(d-1)<deg U Y := by
      apply Classical.byContradiction
      intro m
      have a : Bound U V X (d-1) :=
        fun Y t => Nat.le_of_not_lt fun s => m ⟨Y,t,s⟩
      have f : d ≤ d-1 := minimal _ a
      omega
    obtain ⟨Y,t,z⟩ := b
    have r := weak u v p t
    exact ⟨A,Y,p,t,by omega⟩
  have j : rate V (IbisPrice.nil n) ≤ 0 := by
    apply HemlockPoint.covered (A:=[]) v
    intro F f a z t
    cases t
  have z : Incl (IbisPrice.nil n) X := fun _ k => by cases k
  have t := weak u v p z
  exact ⟨A,IbisPrice.nil n,p,z,by omega⟩

end Ternary.HemlockBounds
