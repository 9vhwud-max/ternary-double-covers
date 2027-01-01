import Ternary.SorrelSliceBookClear

/-! Every survivor clears the other survivors. -/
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
theorem all (q : Kept A m j P) : Clear A m j P := by
  intro y l b s
  obtain ⟨I,p,d⟩ := q y l
  obtain ⟨a,e⟩ := SorrelWitnesses.escape p s
  have t (z : Point n) (h : z∈P) (v : z≠y) (u : Box n) (k : u∈own A z) :
      u∈narrow A m I :=
    SorrelHamming.mem.mpr ⟨SorrelPatchWord.mem.mpr ⟨z,d z h v,k⟩,eligible q h k⟩
  exact ⟨a,fun z h v u k w f g r i => e u (t z h v u k) r (t w f g r i)⟩

end Ternary.SorrelSliceBook
