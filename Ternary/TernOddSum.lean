import Ternary.TernOddNegative

/-! For multiplicity two, the agreement pattern is precisely the signed half sum. -/
namespace Ternary.TernOdd
open Cycle Lift
set_option maxHeartbeats 11600000
set_option maxRecDepth 11606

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
open TernTest (pairs)
def minus (L : List (Box n)) (x : Pt n) := (L.map fun b => neg b x).sum

def ink (L : List (Box n)) : Set n := fun x => decide (minus L x%2=1)

theorem total (L : List (Box n)) (x : Pt n) :
    height L x%4=(tally L (point x)+2*minus L x)%4 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change (wave b x+height L x)%4=(hit b (point x)+tally L (point x)+
      2*(neg b x+minus L x))%4
    rw [Nat.add_mod,signed,ih]
    omega

theorem exactSum (h : Double L) : level L=comp (ink L) := by
  funext x
  simp only [level,TernPhase.half,total,h (point x),comp,ink]
  by_cases a : minus L x%2=1
  · rw [a,show (2+2*minus L x)%4=0 by omega]; rfl
  rw [show minus L x%2=0 by omega,show (2+2*minus L x)%4=2 by omega]; rfl

end Ternary.TernOdd
