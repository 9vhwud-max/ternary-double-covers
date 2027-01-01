import Ternary.TwinstarTestIndex

/-! A partition of genuine occurrences, even for repeated boxes. -/
namespace Ternary.TwinstarTest
open Cycle Lift
set_option maxHeartbeats 11870000
set_option maxRecDepth 11876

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
open TwinstarRaise (raiseBox raise)
open TwinstarPair (TwinTest)
theorem split (p : Picks (raise L) U) :
    ∃ M R A B, L.Perm (M++R) ∧ Picks M A ∧ Picks R B ∧ Routed U A B := by
  induction L generalizing U with
  | nil =>
    change Picks [] U at p
    cases p
    exact ⟨[],[],[],[],List.Perm.refl _,Picks.empty,Picks.empty,by simp [Routed]⟩
  | cons g L ih =>
    change Picks (raiseBox g::raise L) U at p
    cases p with
    | pass t =>
      obtain ⟨M,R,A,B,h,v,w,a⟩ := ih t
      exact ⟨g::M,R,A,B,h.cons g,Picks.pass v,w,a⟩
    | choose e t =>
      obtain ⟨M,R,A,B,h,v,w,a⟩ := ih t
      obtain ⟨u,k⟩ := TwinstarRaise.split e
      rcases u with l|r
      · exact ⟨g::M,R,_,B,h.cons g,Picks.choose k v,w,left a l⟩
      exact ⟨M,g::R,A,_,(h.cons g).trans List.perm_middle.symm,
        v,Picks.choose k w,right a r⟩

end Ternary.TwinstarTest
