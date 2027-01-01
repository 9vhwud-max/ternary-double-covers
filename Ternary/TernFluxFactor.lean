import Ternary.TernWaveBox

/-! Factoring a window along its chosen first side. -/
namespace Ternary.TernFlux
open Cycle Lift
set_option maxHeartbeats 11510000
set_option maxRecDepth 11516

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
theorem fixed (s : Side) (g : Box n) (w : Win n) (a : Fin 3) :
    integral (wave (n:=n+1) (s,g)) (some a,w)=coeff s a*integral (wave g) w := by
  rw [TernVolt.fixed]
  simp only [TernWave.branch,TernVolt.scale]

theorem free (s : Side) (g : Box n) (w : Win n) :
    integral (wave (n:=n+1) (s,g)) (none,w)=
    (coeff s 0+coeff s 1+coeff s 2)*integral (wave g) w := by
  rw [TernVolt.free]
  simp only [TernWave.branch,TernVolt.scale,Nat.add_mul]

end Ternary.TernFlux
