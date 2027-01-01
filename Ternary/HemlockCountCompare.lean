import Ternary.HemlockCountBasis

/-! Comparing free and determining observation lists. -/
namespace Ternary.HemlockCount
open Cycle Lift
set_option maxHeartbeats 13210000
set_option maxRecDepth 13216

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
open HemlockLoose (Lifted)
variable {U V : Band n → Prop} {J : Band n → Band n} {φ : Band n → Bool}
theorem upper (u : Linear U) (p : Free U A) : A.length≤size U := by
  obtain ⟨B,_,t,b⟩ := exactSize U
  rw [←b]
  exact TraceField.compare u p t

theorem lower (u : Linear U) (p : Total U A) : size U≤A.length := by
  obtain ⟨B,q,_,b⟩ := exactSize U
  rw [←b]
  exact TraceField.compare u q p

theorem compare (u : Linear V) (s : ∀ F, U F → V F) : size U ≤ size V := by
  obtain ⟨A,p,_,a⟩ := exactSize U
  rw [←a]
  exact upper u (HemlockFixed.weaken s p)

theorem zero (u : Linear U) (t : ∀ F, U F → ∀ w, F w=false) : size U=0 :=
  Nat.eq_zero_of_le_zero (lower (A:=[]) u (fun F h _ => t F h))

end Ternary.HemlockCount
