import Ternary.SorrelTotalsTrail

/-! All sampled points are distinct. -/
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
theorem nodup (h : Double A) (s : Trail A m j P) : P.Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons z P ih =>
    rw [Trail] at s
    refine List.nodup_cons.mpr ⟨?_,ih s.1⟩
    intro q
    obtain ⟨b,t⟩ := SorrelPatchWord.existsOwner h z
    exact SorrelAllFace.new (s.2 b t).2 (SorrelPatchWord.mem.mpr ⟨z,q,t⟩)

theorem first (s : Trail A m j (y::P)) (t : u∈own A y) (a : v∈past A P) :
    j<fresh v v u := by
  rw [Trail] at s
  exact (s.2 u t).2 v a v a

end Ternary.SorrelTotals
