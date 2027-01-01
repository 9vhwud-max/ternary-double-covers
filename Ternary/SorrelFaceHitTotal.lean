import Ternary.SorrelFaceHitBill

/-! A uniform bound on the total expected charge. -/
namespace Ternary.SorrelFaceHit
open Cycle Lift
set_option maxHeartbeats 15320000
set_option maxRecDepth 15326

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
theorem total {f : List (Point n) → Point n → Rat} (h : Budget f r a)
    (q : Q.length+t≤r+1) :
    draw t (bill f Q)≤t*a := by
  induction t generalizing Q with
  | zero => simp [draw,bill]
  | succ t ih =>
    have p : avg (fun y => draw t (bill f (y::Q)))≤t*a := by
      have d (y : Point n) : draw t (bill f (y::Q))≤t*a :=
        ih (Q:=y::Q) (by rw [List.length_cons];omega)
      have w := SorrelProfile.mono (f:=fun y => draw t (bill f (y::Q))) (g:=fun _ => t*a) d
      rwa [SorrelProfile.constant] at w
    have w := head h (Q:=Q) (t:=t) (by omega)
    rw [draw]
    simp only [bill,SorrelSeed.plus,SorrelProfile.plus,
      Rat.natCast_add,Rat.natCast_ofNat]
    grind

end Ternary.SorrelFaceHit
