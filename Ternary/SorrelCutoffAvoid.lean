import Ternary.SorrelCutoffMany

/-! A necessary dark-boundary bonus for counterexamples. -/
namespace Ternary.SorrelCutoff
open Cycle Lift
set_option maxHeartbeats 15290000
set_option maxRecDepth 15296

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)
open SorrelBridgeSet (limit)
open HemlockWidth (profile)
open HemlockTeller (census occurs)
open HemlockMaps (patterns)
open SorrelTwinBlock (blank)
open SorrelHidden (Shields)
open HemlockRegion (day night)
open HemlockOrth (uniform)
open HemlockTheta (extra)
open IbisSettle (Win)
open HemlockTurn (Deep)
open HemlockTrack (diff)
open TraceList (Null)
open TernShift (Dark)
theorem dark (h : Double A) (t : A.length+k≤2^n) (p : r+3≤stages (7*n/12)) :
    2^n*(k+1)+2*2^r+extra A≤2*night (uniform n) A := by
  have q := many h (by omega) p
  have z := HemlockMaps.dark h t
  omega

theorem avoid (h : Double A) (t : A.length<2^n) (p : r+3≤stages (7*n/12))
    {B : List (Win n)} (a : 2*B.length<2*(2^n+2^r)+extra A) :
    ∃ G w, Deep 2 G ∧ diff (uniform n) G w=true ∧ Null B (diff (uniform n) G) ∧
      ∀ z, diff (uniform n) G z=true → Dark A z := by
  have q := many h (by omega) p
  exact HemlockMaps.robust h t (by omega)

end Ternary.SorrelCutoff
