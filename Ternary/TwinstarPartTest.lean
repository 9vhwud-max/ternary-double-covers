import Ternary.TwinstarPartTwins

/-! The doubled Hall condition is both necessary and sufficient. -/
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
theorem necessary (p : Twin X L) : TwinTest X L := by
  obtain ⟨M,R,v,m,r⟩ := p
  intro Z u
  have a := IbisPoint.basis.mpr m Z u
  have b := IbisPoint.basis.mpr r Z u
  rw [IbisContract.contact v Z]
  omega

theorem criterion : Twin X L ↔ TwinTest X L := ⟨necessary,sufficient⟩

theorem cylinderTest : Test (cylinder X) (raise L) ↔ Twin X L := by
  constructor
  · intro t
    obtain ⟨U,p,_,q,_⟩ := IbisPoint.basis.mp t
    obtain ⟨M,R,A,B,h,u,v,s⟩ := TwinstarTest.split p
    obtain ⟨a,b⟩ := TwinstarLabel.project q s
    exact ⟨M,R,h,IbisSharp.thin u a,IbisSharp.thin v b⟩
  exact fun t => TwinstarPair.liftTest (necessary t)

end Ternary.TwinstarPart
