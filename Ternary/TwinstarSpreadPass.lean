import Ternary.TwinstarGraphRooted

/-! A rooted solution pays every region missing its root. -/
namespace Ternary.TwinstarSpread
open Cycle Lift
set_option maxHeartbeats 12000000
set_option maxRecDepth 12006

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
open TwinstarGraph (Every Rooted)
theorem pass (r : Rooted X L x) (v : Incl Y X) (b : Y x=false) :
    Test Y (keep L X) := by
  obtain ⟨A,p,_,t⟩ := r
  have h : Total (Supported Y) A := by
    rintro F ⟨e,z⟩ a
    apply t F ⟨e,fun y u => z y (IbisPoint.flip v y u)⟩
    intro y c
    rcases List.mem_cons.mp c with q|q
    · rw [q]
      exact z x (by simp [comp,b])
    exact a y q
  obtain ⟨B,u,f,k,d⟩ := IbisSharp.thin (TwinstarGraph.useAll p).1 h
  exact IbisPoint.basis.mpr ⟨B,u,f,k,d⟩

theorem number (r : Rooted X L x) : dim X=price L X+1 := by
  obtain ⟨A,p,u,t⟩ := r
  obtain ⟨B,v,e,d⟩ := IbisFour.basis X
  have k := TraceField.same (IbisSharp.linear X) u t v e
  rw [List.length_cons,(TwinstarGraph.useAll p).2,←IbisSum.exactPrice,d] at k
  exact k.symm

end Ternary.TwinstarSpread
