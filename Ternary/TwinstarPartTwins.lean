import Ternary.TwinstarLabelRestriction

/-! Extracting two basis lists from one lifted transversal. -/
namespace Ternary.TwinstarPart
open Cycle Lift
set_option maxHeartbeats 11890000
set_option maxRecDepth 11896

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
open TwinstarTest (Routed)
def Twin (X : Set n) (L : List (Box n)) :=
  ∃ M R, L.Perm (M++R) ∧ (∃ A, Selection X M A) ∧ (∃ B, Selection X R B)

theorem sufficient (t : TwinTest X L) : Twin X L := by
  obtain ⟨U,p,q⟩ := TwinstarPair.gather t
  obtain ⟨M,R,A,B,h,u,v,s⟩ := TwinstarTest.split p
  obtain ⟨a,b⟩ := TwinstarLabel.project q s
  exact ⟨M,R,h,IbisSharp.thin u a,IbisSharp.thin v b⟩

end Ternary.TwinstarPart
