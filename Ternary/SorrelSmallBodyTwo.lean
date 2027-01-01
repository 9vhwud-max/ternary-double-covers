import Ternary.SorrelSmallBodyOwn

/-! Exactly two labelled occurrences at each point. -/
namespace Ternary.SorrelSmallBody
open Cycle Lift
set_option maxHeartbeats 15210000
set_option maxRecDepth 15216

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
theorem amount (A : List (Box n)) (y : Point n) :
    (own A y).length=tally A y := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    change (own (b::A) y).length=hit b y+tally A y
    rcases hit01 b y with h|h <;> simp [h,own] at ih ⊢ <;> omega

theorem two (h : Double A) (y : Point n) :
    (own A y).length=2 := by rw [amount,h]

end Ternary.SorrelSmallBody
