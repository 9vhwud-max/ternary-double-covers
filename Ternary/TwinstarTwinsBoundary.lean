import Ternary.TwinstarLiftWorst

/-! Connectivity expressed as a crossing test on the actual cube. -/
namespace Ternary.TwinstarTwins
open Cycle Lift
set_option maxHeartbeats 11920000
set_option maxRecDepth 11926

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
open TwinstarLift (Reserve Stable)
def Connected (L : List (Box n)) :=
  ∀ X : Set n, (∃ x, X x=true) → (∃ y, X y=false) → Cross L X

theorem live (e : 0<dim X) : ∃ x, X x=true := by
  apply Classical.byContradiction
  intro d
  have g : comp X=full n := by
    funext x
    cases v : X x
    · simp [comp,full,v]
    exact False.elim (d ⟨x,v⟩)
  have k := IbisFour.balance X
  rw [g,IbisPrice.whole] at k
  omega

theorem oldPoint (p : Incl Y X) (e : X x=false) : Y x=false := by
  cases a : Y x
  · rfl
  have v := p x a
  rw [e] at v
  contradiction

end Ternary.TwinstarTwins
