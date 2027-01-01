import Ternary.HemlockShadowTwo

/-! Two invisible words with a non-even intersection. -/
namespace Ternary.HemlockShadow
open Cycle Lift
set_option maxHeartbeats 13000000
set_option maxRecDepth 13006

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
theorem broken (p : Even F) (q : Even G)
    (a : F x=true) (b : F y=false) (c : G y=true) : ¬ Even (cap F G) := by
  obtain ⟨z,u,v⟩ := TraceMeet.intersect p q a c
  intro e
  have s : cap F G z=true := IbisTilt.inside.mpr ⟨u,v⟩
  have r : add G (cap F G) y=true := by simp [add,cap,b,c]
  have m : Even (add G (cap F G)) := TraceCode.linear n q e
  obtain ⟨w,o,t⟩ := TraceMeet.intersect e m s r
  have l := (IbisTilt.inside.mp o).2
  simp [add,o,l] at t

theorem pair (h : Double L) (s : L.length < 2^n) (A : List (Pt n)) :
    ∃ F G, Residual L A F ∧ Residual L A G ∧ ¬ Even (cap F G) := by
  obtain ⟨F,G,_,_,p,q,a,b,c⟩ := two (U:=Residual L A) (needed h s A)
  exact ⟨F,G,p.1,q.1,broken p.1.1 q.1.1 a b c⟩

end Ternary.HemlockShadow
