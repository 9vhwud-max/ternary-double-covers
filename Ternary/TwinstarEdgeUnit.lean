import Ternary.TwinstarRobustGap

/-! Every minimal obstruction misses by precisely one. -/
namespace Ternary.TwinstarEdge
open Cycle Lift
set_option maxHeartbeats 11970000
set_option maxRecDepth 11976

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open TraceList (Null Free Total)
open IbisSum (meets keep)
open IbisCases (Picks)
open IbisCarry (rest send)
open SkylitDark (Demand Safe)
open SkylitBound (Cross)
variable {A B C : List (Pt n)} {U : List (Pt (n+1))}
open IbisCases (site scope)
open IbisRegion (Within points)
variable {W : Set n} {y : Pt n} {d : Nat}
open TwinstarMissing (less off Critical)
open TwinstarRobust (localRank lost)
theorem live (h : Critical X L) : ∃ x, X x=true := by
  apply Classical.byContradiction
  intro v
  have a : comp X=full n := by
    funext z
    cases e : X z with
    | true => exact False.elim (v ⟨_,e⟩)
    | false => simp [comp,e,full]
  have b := IbisFour.balance X
  rw [a,IbisPrice.whole] at b
  have c := h.1
  omega

theorem pin (h : Critical X L) (e : X x=true) :
    dim X=price L X+1 ∧ dim (off X (site x))=price L X ∧
    price L (off X (site x))=price L X := by
  have a := h.1
  have b := h.2 _ (TwinstarMissing.remove e)
  have c := TwinstarRobust.mono (TwinstarMissing.left X (site x)) L
  have q := TwinstarRobust.localBound X (site x)
  have r := IbisCases.siteRank x
  unfold localRank at q
  omega

theorem size (h : Critical X L) : dim X=price L X+1 := by
  obtain ⟨x,t⟩ := live h
  exact (pin h t).1

end Ternary.TwinstarEdge
