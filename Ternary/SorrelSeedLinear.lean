import Ternary.SorrelSeedDraw

/-! Linearity of sample averages. -/
namespace Ternary.SorrelSeed
open Cycle Lift
set_option maxHeartbeats 15300000
set_option maxRecDepth 15306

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
theorem plus (t : Nat) (f g : List (Point n) → Rat) :
    draw t (fun P => f P+g P)=draw t f+draw t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [draw,draw,draw]
    simp only [ih,SorrelProfile.plus]

theorem scale (t : Nat) (a : Rat) (f : List (Point n) → Rat) :
    draw t (fun P => a*f P)=a*draw t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [draw,draw]
    simp only [ih,SorrelProfile.scale]

end Ternary.SorrelSeed
