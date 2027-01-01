import Ternary.HemlockDawnLayer

/-! The physical readings survive in layer zero. -/
namespace Ternary.HemlockDense
open Cycle Lift
set_option maxHeartbeats 13430000
set_option maxRecDepth 13436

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
open HemlockDegree (arena Act Active stop)
open HemlockLight (drop)
variable {z : Win n}
open HemlockFlow (scalar)
open HemlockWing (Inside Relations)
open HemlockClock (Live)
open HemlockSpan (Outputs Additive Blanked)
open HemlockVisual (Dual)
open HemlockRegion (night day)
open HemlockFlow (product)
open TernShift (Visible)
open HemlockOrth (every uniform)
open HemlockSigned (Bright)
open TraceLine (Even)
open TraceShell (grid grow)
variable {X Y : IbisRegion.Set n} {b : Box n} {R : List (Pt n)}
open HemlockFare (fixed)
open HemlockWidth (single profile flag mask top)
variable {j : Nat} {s : Side}
open HemlockSignal (Starred)
open HemlockDawn (Layer)
theorem field (h : Double L) (e : Even X) : Layer L 0 (read X) := by
  refine ⟨HemlockConnect.field h e,?_⟩
  intro w p
  by_cases t : level w=0
  · exact Nat.le_of_eq ((HemlockWidth.empty w).mpr t)
  have v := HemlockSignal.inactive e (Nat.pos_of_ne_zero t)
  rw [v] at p; contradiction

theorem physical (h : Double L) (p : Free Even R) :
    Free (Layer L 0) (R.map fixed) := by
  induction R with
  | nil => exact True.intro
  | cons x R ih =>
    obtain ⟨⟨X,t,r,q⟩,m⟩ := p
    refine ⟨⟨_,field h t,(HemlockFare.hits X x).trans r,?_⟩,ih m⟩
    intro w e
    obtain ⟨y,a,rfl⟩ := List.mem_map.mp e
    exact (HemlockFare.hits X y).trans (q _ a)

theorem start (h : Double L) : 2^n≤size (Layer L 0) := by
  have a := HemlockCount.upper (U:=Layer L 0) (HemlockDawn.linear L 0)
    (physical h (TraceEdge.free n))
  rwa [List.length_map,TraceShell.size] at a

end Ternary.HemlockDense
