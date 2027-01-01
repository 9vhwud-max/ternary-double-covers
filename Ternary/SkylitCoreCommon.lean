import Ternary.TernDeleteThreshold

/-! The common section of all three fixed-letter slices. -/
namespace Ternary.SkylitCore
open Cycle Lift
set_option maxHeartbeats 11660000
set_option maxRecDepth 11666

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
def core (P : Set (n+1)) := cap (cap (part P 0) (part P 1)) (part P 2)

theorem member : core P x=true ↔ ∀ a, part P a x=true := by
  simp only [core,IbisTilt.inside]
  constructor
  · rintro ⟨⟨u,v⟩,w⟩ a
    rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) a with rfl|rfl|rfl <;> assumption
  exact fun t => ⟨⟨t 0,t 1⟩,t 2⟩

theorem smaller (P : Set (n+1)) (a : Fin 3) : Incl (core P) (part P a) :=
  fun _ t => member.mp t a

theorem dual (P : Set (n+1)) : comp (core P)=IbisThree.spread (comp P) := by
  funext x
  simp [comp,core,cap,IbisThree.spread,cup,part]

end Ternary.SkylitCore
