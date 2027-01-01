import Ternary.TwinstarLiftSlack

/-! Exact deletion resilience for two disjoint representative bases. -/
namespace Ternary.TwinstarLift
open Cycle Lift
set_option maxHeartbeats 11910000
set_option maxRecDepth 11916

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
open TwinstarPart (Twin)
theorem criterion : Reserve X L r ↔ Stable X L r := by
  refine ⟨stable,?_⟩
  intro t Y u e
  obtain ⟨M,R,p,v,a⟩ := IbisBalance.choose L Y r
  have k := TwinstarPart.necessary (t M R p (by omega)) Y u
  have j := IbisContract.contact p Y
  omega

theorem destroys (u : Incl Y X) (e : 0<dim Y) (v : price L Y<2*dim Y+r) :
    ∃ M R, L.Perm (M++R) ∧ R.length≤r ∧ ¬Twin X M := by
  obtain ⟨M,R,p,z,a⟩ := IbisBalance.choose L Y r
  refine ⟨M,R,p,by omega,?_⟩
  intro t
  have k := TwinstarPart.necessary t Y u
  have j := IbisContract.contact p Y
  omega

end Ternary.TwinstarLift
