import Ternary.SorrelSmallBodyTwo

/-! The complete occurrence history. -/
namespace Ternary.SorrelPatchWord
open Cycle Lift
set_option maxHeartbeats 15220000
set_option maxRecDepth 15226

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
def past (A : List (Box n)) (P : List (Point n)) := P.flatMap (own A)

theorem cons (A : List (Box n)) (y : Point n) (P : List (Point n)) :
    past A (y::P)=own A y ++ past A P := by simp [past]

theorem mem : u∈past A P ↔ ∃ z∈P, u∈own A z := by simp [past]

end Ternary.SorrelPatchWord
