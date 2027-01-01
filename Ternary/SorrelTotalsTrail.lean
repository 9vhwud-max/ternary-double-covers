import Ternary.SorrelPatchWordLabels

/-! Escape from the union of every two older profiles. -/
namespace Ternary.SorrelTotals
open Cycle Lift
set_option maxHeartbeats 15230000
set_option maxRecDepth 15236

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
def Trail (A : List (Box n)) (m j : Nat) : List (Point n) → Prop
  | [] => True
  | y::P => Trail A m j P ∧ ∀ b∈own A y, singles b<m ∧ Escape (past A P) j b

theorem bound (s : Trail A m j P) (q : u∈past A P) : singles u<m := by
  induction P with
  | nil => cases q
  | cons z P ih =>
    rw [Trail] at s
    rw [SorrelPatchWord.cons,List.mem_append] at q
    rcases q with t|t
    · exact (s.2 u t).1
    exact ih s.1 t

end Ternary.SorrelTotals
