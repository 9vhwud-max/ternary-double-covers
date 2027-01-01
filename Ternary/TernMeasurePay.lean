import Ternary.TernMeasureCount

/-! Two marks whenever any visible pattern reads one. -/
namespace Ternary.TernMeasure
open Cycle Lift
set_option maxHeartbeats 11530000
set_option maxRecDepth 11536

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
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
theorem empty (p : Paired L) : shade L=IbisPrice.nil n := by
  funext x
  simp [shade,p x,IbisPrice.nil]

theorem even (p : Paired L) (w : Win n) : count L w%2=0 := by
  rw [parity,empty p,blank]
  rfl

theorem twice (p : Paired L) (h : Visible L X) (w : Win n) :
    2*TernPhase.bit (read X w)≤count L w := by
  have u := even p w
  by_cases v : count L w=0
  · rw [h w (dark.mpr v)]; exact Nat.zero_le _
  cases read X w <;> simp [TernPhase.bit] <;> omega

end Ternary.TernMeasure
