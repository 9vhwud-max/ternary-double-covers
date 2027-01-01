import Ternary.SorrelMeasureCompress

/-! Exponentially many nonempty profiles and extra bright dimensions. -/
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
theorem many (h : Double A) (t : A.length≤2^n) (p : r+3≤stages (7*n/12)) :
    2^r≤patterns A := by
  have w := SorrelBridgeSet.arithmetic (k:=7*n/12) (n:=n) (by omega) (by omega)
  have l : 0<limit n := by omega
  obtain ⟨L,f,q,s⟩ := SorrelMeasure.compress A l 0
  have v := SorrelHidden.wide h t q (r:=r) (by omega) s
  omega

theorem bright (h : Double A) (t : A.length≤2^n) (p : r+3≤stages (7*n/12)) :
    2^n+2^r≤day (uniform n) A :=
  Nat.le_trans (Nat.add_le_add_left (many h t p) _)
    (HemlockTeller.support h (2^n-1))

end Ternary.SorrelCutoff
