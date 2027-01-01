import Ternary.HemlockBudgetRank

/-! Exact local test for a balanced rainbow. -/
namespace Ternary.HemlockBound
open Cycle Lift
set_option maxHeartbeats 13040000
set_option maxRecDepth 13046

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
open TracePoint (point)
open IbisBound (sig)
open IbisSlice (add)
open IbisWhole (shade)
open IbisPoint (price)
open IbisSum (keep meets)
open TernShift (Paired)
variable {L M R : List (Box n)} {b g : Box n}
open HemlockKern (code load)
open HemlockScale (Check)
open HemlockForce (Residual)
open TraceLine (set)
variable {t u : Fin n} {a b c : Fin 3}
open HemlockCode (red rainbow oddAt)
open HemlockPayment (Balanced)
def Spectrum (L : List (Box n)) (X : Set n) (A : List (Pt n)) :=
  ∃ F G, onSet Even X F ∧ onSet Even X G ∧ Balanced L A F G ∧
    ∃ x t, rainbow F G x t=true

theorem exactly : Spectrum L X A ↔ 2 ≤ deg (Residual L A) X := by
  constructor
  · rintro ⟨F,G,⟨f,u⟩,⟨g,v⟩,m,x,t,h⟩
    obtain ⟨p,q⟩ := HemlockPayment.together.mp m
    exact HemlockBudget.rich (U:=Residual L A) (HemlockBudget.linear L A)
      ⟨⟨f,p⟩,u⟩ ⟨⟨g,q⟩,v⟩ h
  intro k
  obtain ⟨F,G,_,_,⟨⟨p,e⟩,u⟩,⟨⟨q,j⟩,v⟩,a,b,c⟩ :=
    HemlockShadow.two (U:=Residual L A) k
  exact ⟨F,G,⟨p,u⟩,⟨q,v⟩,HemlockPayment.together.mpr ⟨e,j⟩,
    HemlockCode.existsLine p q (HemlockShadow.broken p q a b c)⟩

end Ternary.HemlockBound
