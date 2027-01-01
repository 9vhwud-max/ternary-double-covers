import Ternary.HemlockTellerBound

/-! Every represented positive profile requires another dark cycle. -/
namespace Ternary.HemlockMaps
open Cycle Lift
set_option maxHeartbeats 13450000
set_option maxRecDepth 13456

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
open HemlockTeller (census)
def patterns (L : List (Box n)) := census L (2^n-1)

theorem dark (h : Double L) (t : L.length+k≤2^n) :
    2^n*(k+1)+2*patterns L+extra L≤2*night (uniform n) L := by
  have b := HemlockRegion.balance (uniform n) h
  have a : 2^n+patterns L≤day (uniform n) L := HemlockTeller.support h _
  have p := Nat.mul_le_mul_left (2^n) t
  rw [Nat.mul_add] at b p
  rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_one] at b
  omega

theorem force (h : Double L) (t : L.length<2^n) :
    2*(2^n+patterns L)+extra L≤2*night (uniform n) L := by
  have v := dark (k:=1) h t
  omega

end Ternary.HemlockMaps
