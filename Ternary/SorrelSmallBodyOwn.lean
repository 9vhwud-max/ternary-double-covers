import Ternary.SorrelAllFaceFresh

/-! A list of actual owners, with multiplicities. -/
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
def own (A : List (Box n)) (y : Point n) :=
  A.filter fun b => decide (hit b y=1)

theorem hit01 (b : Box n) (y : Point n) : hit b y=0 ∨ hit b y=1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [hit]
    have k := ih b.2 y.2
    rcases k with h|h
    · exact Or.inl (by rw [h,Nat.mul_zero])
    rw [h,Nat.mul_one]
    cases b.1 <;> simp only [Side.hit] <;> split <;> simp_all

theorem mem {y : Point n} : u∈own A y ↔ u∈A ∧ hit u y=1 := by
  simp [own]

end Ternary.SorrelSmallBody
