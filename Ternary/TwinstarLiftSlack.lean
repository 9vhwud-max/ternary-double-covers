import Ternary.TwinstarDirectVisible

/-! A budget that survives arbitrary occurrence deletions. -/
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
def Reserve (X : Set n) (L : List (Box n)) (d : Nat) :=
  ∀ Y, Incl Y X → 0<dim Y → 2*dim Y+d≤price L Y

def Stable (X : Set n) (L : List (Box n)) (d : Nat) :=
  ∀ M R, L.Perm (M++R) → R.length≤d → Twin X M

theorem stable (u : Reserve X L r) : Stable X L r := by
  intro M R p v
  apply TwinstarPart.sufficient
  intro Y t
  by_cases e : 0<dim Y
  · have f := u Y t e
    have g := IbisContract.contact p Y
    have a : price R Y≤R.length := IbisMasks.limited _ _
    omega
  omega

end Ternary.TwinstarLift
