import Ternary.SorrelWitnessesDistinct

/-! A fully symmetric separation condition. -/
namespace Ternary.SorrelSliceBook
open Cycle Lift
set_option maxHeartbeats 15400000
set_option maxRecDepth 15406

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
open SorrelFaceHit (Budget bill)
variable {f : List (Point n) → Point n → Rat}
open SorrelPrescribe (keep)
open SorrelCodebook (fee mask)
open SorrelHamming (narrow test)
def Clear (A : List (Box n)) (m j : Nat) (P : List (Point n)) :=
  ∀ y∈P, ∀ b∈own A y, singles b<m ∧
    ∀ z∈P, z≠y → ∀ u∈own A z, ∀ w∈P, w≠y → ∀ v∈own A w, j<fresh u v b

def Kept (A : List (Box n)) (m j : Nat) (P : List (Point n)) :=
  ∀ y∈P, ∃ I, test A m j I y<1 ∧ ∀ z∈P, z≠y → z∈I

theorem eligible (q : Kept A m j P) (l : y∈P) (s : u∈own A y) :
    singles u<m := by
  obtain ⟨_,p,_⟩ := q y l
  exact (SorrelWitnesses.escape p s).1

end Ternary.SorrelSliceBook
