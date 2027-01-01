import Ternary.SorrelSeedLinear

/-! Interchanging one point with the remaining sample. -/
namespace Ternary.SorrelTwin
open Cycle Lift
set_option maxHeartbeats 15310000
set_option maxRecDepth 15316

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
open SorrelSafe (risks)
variable {L : List (Box n)} {Q : List (Point n)} {t : Nat}
open SorrelSeed (draw)
theorem swap (t : Nat) (f : Point k → List (Point n) → Rat) :
    avg (fun y => draw t (f y))=draw t (fun P => avg (fun y => f y P)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [avg]
    simp only [avg,SorrelSeed.scale,SorrelSeed.plus]
    rw [ih (fun x P => f (0,x) P),ih (fun x P => f (1,x) P),ih (fun x P => f (2,x) P)]

end Ternary.SorrelTwin
