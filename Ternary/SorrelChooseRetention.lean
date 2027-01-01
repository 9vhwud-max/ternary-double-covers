import Ternary.SorrelChooseSample

/-! Keeping more than half under a uniform conditional budget. -/
namespace Ternary.SorrelChoose
open Cycle Lift
set_option maxHeartbeats 15350000
set_option maxRecDepth 15356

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
theorem select (s : Budget f (2*t) half) (p : ∀ I y, 0≤f I y)
    (q : ∀ I y, f I y<1 → y∉I) :
    ∃ R : List (Point n), t<R.length ∧ R.Nodup ∧
      ∀ y∈R, ∃ I, f I y<1 ∧ ∀ z∈R, z≠y → z∈I := by
  obtain ⟨P,e,d⟩ := sample s
  refine ⟨keep f [] P,?_,SorrelPrescribe.distinct q _ _,fun _ v => SorrelSpecimen.others v⟩
  have w := SorrelPrescribe.loss p [] P
  rw [e,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat] at w
  apply Rat.natCast_lt_natCast.mp
  grind

end Ternary.SorrelChoose
