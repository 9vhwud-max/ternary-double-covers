import Ternary.SorrelSpecimenOthers

/-! An odd sample of low total cost. -/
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
theorem sample (s : Budget f (2*t) half) :
    ∃ P, P.length=2*t+1 ∧ bill f [] P<(t:Rat)+1 := by
  have u := SorrelFaceHit.total s (Q:=[]) (t:=2*t+1) (by simp)
  apply SorrelTwin.find
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat] at u
  have a : (2*(t:Rat)+1)*half=t+half := by
    calc
      _ = (2*half)*t+half := by grind
      _ = _ := by rw [halves,Rat.one_mul]
  rw [a] at u
  have z : half<1 := by decide +kernel
  grind

end Ternary.SorrelChoose
