import Ternary.HemlockDegreeArena

/-! Scalar linear questions on the window space. -/
namespace Ternary.HemlockDegree
open Cycle Lift
set_option maxHeartbeats 13220000
set_option maxRecDepth 13226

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
open HemlockCount (size)
theorem cycles (D : Gates n) : 2*size (Closed D)=4^n+2^n := by
  obtain ⟨A,p,t,e⟩ := HemlockCount.exactSize (Closed D)
  have s := HemlockFixed.sharp D p t
  omega

def Act (φ : Band n → Bool) :=
  ∀ F G, φ (fun z => F z ^^ G z)=(φ F ^^ φ G)

def Active (U : Band n → Prop) (φ : Band n → Bool) :=
  ∃ F, U F ∧ φ F=true

def stop (U : Band n → Prop) (φ : Band n → Bool) (F : Band n) :=
  U F ∧ φ F=false

theorem check (u : Linear U) (p : Act φ) : Linear (stop U φ) := by
  rintro F G ⟨h,e⟩ ⟨k,r⟩
  exact ⟨u h k,by rw [p,e,r];rfl⟩

end Ternary.HemlockDegree
