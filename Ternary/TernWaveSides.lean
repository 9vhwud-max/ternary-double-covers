import Ternary.TernPhaseWindow

/-! Opposite signs at the two ends of each pair side. -/
namespace Ternary.TernWave
open Cycle Lift
set_option maxHeartbeats 11500000
set_option maxRecDepth 11506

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
def coeff : Side → Fin 3 → Nat
  | .one b, a => if a=b then 1 else 0
  | .omitOne b, a => if a=b then 0 else if a.val=(b.val+1)%3 then 1 else 3

theorem reduce (s : Side) (a : Fin 3) : coeff s a%2=s.hit a := by
  cases s with
  | one b => exact (show ∀ b a : Fin 3, coeff (.one b) a%2=(Side.one b).hit a by decide) b a
  | omitOne b => exact (show ∀ b a : Fin 3, coeff (.omitOne b) a%2=(Side.omitOne b).hit a by decide) b a

theorem short (a : Fin 3) :
    coeff (.one a) 0+coeff (.one a) 1+coeff (.one a) 2=1 := by
  exact (show ∀ a : Fin 3, coeff (.one a) 0+coeff (.one a) 1+coeff (.one a) 2=1
    by decide) a

theorem long (a : Fin 3) :
    coeff (.omitOne a) 0+coeff (.omitOne a) 1+coeff (.omitOne a) 2=4 := by
  exact (show ∀ a : Fin 3, coeff (.omitOne a) 0+coeff (.omitOne a) 1+
    coeff (.omitOne a) 2=4 by decide) a

end Ternary.TernWave
