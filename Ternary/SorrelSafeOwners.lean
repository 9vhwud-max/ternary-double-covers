import Ternary.SorrelSafeMidpoint

/-! Simultaneous avoidance by every actual owner of that word. -/
namespace Ternary.SorrelSafe
open Cycle Lift
set_option maxHeartbeats 15150000
set_option maxRecDepth 15156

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
theorem point (h : Double A) (c : LowCost A m) (L : List ι)
    (X : ι → Face n) (u : ι → Nat) (p : tot L (fun i => toll (X i) (u i))<leak*half) :
    ∃ y, ∀ b∈A, hit b y=1 →
      singles b<m ∧ ∀ i∈L, u i<singletons (X i) b := by
  obtain ⟨y,v⟩ := locate h c L X u p
  have a := SorrelBroad.positive A m y
  have z (i : ι) := SorrelCounted.positive A (X i) (u i) y
  have t : 0≤risks A L X u y := SorrelSum.nonneg (fun i _ => z i)
  refine ⟨y,?_⟩
  intro b s k
  refine ⟨SorrelBroad.small (by grind) s k,?_⟩
  intro i l
  have q : poor A (X i) (u i) y≤risks A L X u y := SorrelCore.entry l z
  exact SorrelBroad.enough (by grind) s k

end Ternary.SorrelSafe
