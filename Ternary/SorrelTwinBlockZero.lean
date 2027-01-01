import Ternary.SorrelBridgeSetEscape
import Ternary.HemlockMapsRobust

/-! A zero-profile sentinel and single-axis bits. -/
namespace Ternary.SorrelTwinBlock
open Cycle Lift
set_option maxHeartbeats 15260000
set_option maxRecDepth 15266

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
def blank : (n : Nat) → Box n
  | 0 => ()
  | i+1 => (Side.omitOne 0,blank i)

theorem zero (n : Nat) : profile (blank n)=0 ∧ singles (blank n)=0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [blank,profile,HemlockWidth.single,singles,thin,ih]

theorem bit (s : Side) : HemlockWidth.single s=thin s ∧ thin s≤1 := by
  cases s <;> simp [HemlockWidth.single,thin]

end Ternary.SorrelTwinBlock
