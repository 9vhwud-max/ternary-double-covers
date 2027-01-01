import Ternary.TwinstarRaiseBox

/-! Hitting an arbitrary lifted set means hitting its two-letter shadow. -/
namespace Ternary.TwinstarRaise
open Cycle Lift
set_option maxHeartbeats 11850000
set_option maxRecDepth 11856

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
open TwinstarLayer (cylinder drop)
theorem touch (P : Set (n+1)) (g : Box n) :
    meets P (raiseBox g)=meets (drop P) g := by
  apply Bool.eq_iff_iff.mpr
  rw [IbisSum.contact,IbisSum.contact]
  constructor
  · rintro ⟨z,u,h⟩
    obtain ⟨e,k⟩ := split h
    refine ⟨rest z,IbisOrder.test.mpr ?_,k⟩
    have a : part P (z 0) (rest z)=true := by
      change P (grow (z 0) (fun i => z i.succ))=true
      rw [TraceShell.parts]
      exact u
    rcases e with v|v
    · rw [v] at a; exact Or.inl a
    · rw [v] at a; exact Or.inr a
  rintro ⟨x,u,h⟩
  rcases IbisOrder.test.mp u with t|t
  · exact ⟨grow 0 x,t,(fixed _ _ _).mpr ⟨by decide,h⟩⟩
  · exact ⟨grow 1 x,t,(fixed _ _ _).mpr ⟨by decide,h⟩⟩

end Ternary.TwinstarRaise
