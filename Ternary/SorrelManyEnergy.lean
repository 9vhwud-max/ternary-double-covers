import Ternary.SorrelManyPaid

/-! The total compensated average measures the list length. -/
namespace Ternary.SorrelMany
open Cycle Lift
set_option maxHeartbeats 15120000
set_option maxRecDepth 15126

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
def priceTag (b : Box n) (y : Point n) : Rat := 2^singles b*(hit b y:Rat)

def energy (A : List (Box n)) (y : Point n) :=
  tot A (fun b => priceTag b y)

theorem identity (A : List (Box n)) :
    3^n*avg (energy A)=(A.length:Rat)*2^n := by
  unfold energy priceTag
  rw [SorrelProfile.swap,←SorrelSum.scale,←SorrelSum.constant]
  apply SorrelSum.same
  intro b _
  rw [SorrelProfile.scale,single]

end Ternary.SorrelMany
