import Ternary.HemlockRateBalance

/-! Uncrossing and locating a detectable coordinate. -/
namespace Ternary.HemlockRate
open Cycle Lift
set_option maxHeartbeats 12780000
set_option maxRecDepth 12786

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
theorem sub (v : Linear V) (X Y : Set n) :
    rate V (cap X Y) + rate V (cup X Y) ≤ rate V X + rate V Y := by
  have a : cap (comp X) (comp Y)=comp (cup X Y) := by
    funext x
    simp [IbisTilt.cap,comp,IbisOrder.cup]
  have b : cup (comp X) (comp Y)=comp (cap X Y) := by
    funext x
    simp [IbisTilt.cap,comp,IbisOrder.cup]
  have t := TwinstarRegion.super (V:=V) v (comp X) (comp Y)
  rw [a,b] at t
  have h := account (V:=V) v (cap X Y)
  have k := account (V:=V) v (cup X Y)
  have p := account (V:=V) v X
  have q := account (V:=V) v Y
  omega

theorem peak (v : Linear V) (p : 0 < rate V X) :
    ∃ x, X x = true ∧ ∃ F, V F ∧ F x = true := by
  apply Classical.byContradiction
  intro no
  have h : onSet V (comp X) = onSet V (full n) := by
    rw [whole]
    funext F
    apply propext
    refine ⟨fun u => u.1, fun u => ⟨u,?_⟩⟩
    intro x a
    cases e : X x with
    | false => simp [comp,e]
    | true => exact False.elim (no ⟨x,e,F,u,a⟩)
  obtain ⟨A,_,t,e⟩ := TwinstarCode.exactSize V (comp X)
  rw [h] at t
  have z := TwinstarField.lower v t
  unfold rate at p
  omega

end Ternary.HemlockRate
