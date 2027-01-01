import Ternary.HemlockCrossPay

/-! A point that works against every tight obstruction. -/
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
def Good (U V : Set n → Prop) (X : Set n) (d : Nat) (x : Pt n) :=
  X x=true ∧ (∃ F, V F ∧ F x=true) ∧
    ∀ Y, Tight U V X d Y → Y x=false → rate V Y < rate V (cup Y (site x))

theorem choose (u : Linear U) (v : Linear V) (b : Bound U V X d)
    (h : d < deg U X) : ∃ x, Good U V X d x := by
  by_cases e : ∃ Z, Positive U V X d Z
  · obtain ⟨Z,k⟩ := e
    obtain ⟨W,p,m⟩ := HemlockTight.minimal k
    obtain ⟨x,t,a⟩ := HemlockRate.peak v p.2
    refine ⟨x,p.1.1 x t,a,?_⟩
    intro Y r j
    exact charge v t a (HemlockTight.capZero u v b p m t r j)
      (HemlockTight.split u v b r p.1).2
  have z := b X (IbisTilt.refl X)
  obtain ⟨x,t,a⟩ := HemlockRate.peak (V:=V) v (X:=X) (by omega)
  refine ⟨x,t,a,?_⟩
  intro Y r _
  have m : rate V Y=0 := Nat.eq_zero_of_not_pos fun p => e ⟨Y,r,p⟩
  have f := HemlockRate.mono (V:=V) v (IbisTilt.right Y (site x))
  rw [HemlockResidue.live v a] at f
  omega

end Ternary.HemlockCross
