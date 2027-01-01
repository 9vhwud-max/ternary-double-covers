import Ternary.SorrelMeasureCollect

/-! The census pays for a directed covering. -/
namespace Ternary.SorrelMeasure
open Cycle Lift
set_option maxHeartbeats 15280000
set_option maxRecDepth 15286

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
open SorrelTwinBlock (blank)
open SorrelHidden (Shields)
theorem compress (A : List (Box n)) (s : 0<m) (j : Nat) :
    ∃ L : List (Box n), L.length≤patterns A+1 ∧ (∀ b∈L, singles b<m) ∧ Shields A L m j := by
  obtain ⟨L,f,t,q⟩ := collect A s (2^n-1)
  refine ⟨L,f,t,?_⟩
  intro b a w
  have v := HemlockWidth.bound b
  obtain ⟨c,u,d⟩ := q b a w (by omega)
  exact ⟨c,u,by rw [SorrelTwinBlock.equal d];exact Nat.zero_le _⟩

end Ternary.SorrelMeasure
