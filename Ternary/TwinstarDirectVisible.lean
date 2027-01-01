import Ternary.TwinstarDirectSafe

/-! Covers admit two bases on every visible region, simultaneously using distinct occurrences. -/
namespace Ternary.TwinstarDirect
open Cycle Lift
set_option maxHeartbeats 11900000
set_option maxRecDepth 11906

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
theorem allRegions (h : Paired L) (v : Visible L X) (p : Incl Y X) : Twin Y L :=
  safe h (SkylitDark.subset (SkylitDark.visible v) p)

theorem perturbed (h : Double L) (t : L.Perm (M++R)) (s : Bool) (e : Even X) :
    Twin (comp (IbisSlice.add (TernEven.defect L M s) X)) L :=
  visible (TernShift.even h) (TernSign.cover h t s e)

theorem whereSafe (h : Paired L) (s : Safe L X) :
    ∃ M R A B, L.Perm (M++R) ∧ Selection X M A ∧ Selection X R B ∧
      IbisRegion.Within X A ∧ IbisRegion.Within X B ∧ A.Nodup ∧ B.Nodup := by
  obtain ⟨M,R,p,⟨A,u⟩,⟨B,v⟩⟩ := safe h s
  obtain ⟨a,b,_⟩ := IbisSupport.info u
  obtain ⟨c,d,_⟩ := IbisSupport.info v
  exact ⟨M,R,A,B,p,u,v,a,c,b,d⟩

end Ternary.TwinstarDirect
