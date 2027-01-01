import Ternary.SorrelManyEnergy

/-! A high-singleton budget from the number of boxes. -/
namespace Ternary.SorrelRare
open Cycle Lift
set_option maxHeartbeats 15130000
set_option maxRecDepth 15136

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
def LowCost (A : List (Box n)) (m : Nat) :=
  2*A.length*2^n≤3^n*2^m

theorem bound (c : LowCost A m) :
    ((2:Rat)^m)⁻¹*avg (energy A)≤half := by
  have t := Rat.natCast_le_natCast.mpr c
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at t
  have q := SorrelMany.identity A
  have p := Rat.pow_pos (n:=m) (show (0:Rat)<2 by decide)
  apply Rat.le_of_mul_le_mul_left _ p
  rw [←Rat.mul_assoc,cancelInv p,Rat.one_mul]
  apply Rat.le_of_mul_le_mul_left (c:=(3:Rat)^n) _ (Rat.pow_pos (by decide))
  apply Rat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [q]
  have z : 2*(3^n*(2^m*half))=3^n*2^m := by
    calc
      _ = (2*half)*(3^n*2^m) := by grind
      _ = _ := by rw [show 2*half=1 by decide +kernel,Rat.one_mul]
  rw [z]
  grind

end Ternary.SorrelRare
