import Ternary.SorrelSafeOwners

/-! A common rational budget for exponentially many masks. -/
namespace Ternary.SorrelMix
open Cycle Lift
set_option maxHeartbeats 15160000
set_option maxRecDepth 15166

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
theorem budget (L : List ι) (X : ι → Face n) (u : ι → Nat)
    (s : L.length≤2^r) (q : ∀ i∈L, u i+r+3≤stages (count (X i))) :
    tot L (fun i => toll (X i) (u i))<leak*half := by
  have t : tot L (fun i => toll (X i) (u i))*2^(r+1)≤L.length*half := by
    rw [←SorrelSum.right]
    apply SorrelSum.cap
    intro i a
    apply SorrelExtend.cheap
    have := q i a
    omega
  have u0 := Rat.natCast_le_natCast.mpr s
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at u0
  have v := Rat.mul_le_mul_of_nonneg_right u0 SorrelPanel.positive
  have w := Rat.mul_lt_mul_of_pos_right (show half<leak by decide +kernel)
    (Rat.pow_pos (n:=r) (show (0:Rat)<2 by decide))
  apply (Rat.mul_lt_mul_right (Rat.pow_pos (n:=r+1) (show (0:Rat)<2 by decide))).mp
  have a : leak*half*2^(r+1)=leak*2^r := by
    rw [Rat.pow_succ]
    calc
      _ = leak*2^r*(2*half) := by grind
      _ = _ := by rw [show 2*half=1 by decide +kernel,Rat.mul_one]
  rw [a]
  grind

end Ternary.SorrelMix
