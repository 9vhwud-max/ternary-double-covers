import Ternary.SorrelRareUpper

/-! Eligibility of the half-dimensional threshold. -/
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
theorem compare (s : 12≤n) :
    (4:Nat)*8^n ≤9^n := by
  have v := Nat.mul_le_mul (show 4*8^12≤9^12 by decide)
    (Nat.pow_le_pow_left (show 8≤9 by decide) (n-12))
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,show 12+(n-12)=n by omega] at v
  exact v

theorem cheap (s : 12≤n) (q : n≤2*m) (u : A.length≤2^n) : LowCost A m := by
  have a := Nat.pow_le_pow_right (show 0<2 by decide) q
  have l := Nat.mul_le_mul (compare s) a
  have t : (2*2^n*2^n)^2≤(3^n*2^m)^2 := by
    have a : ((2*2)^n)^2=(4*4)^n := by
      rw [←Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul]
    have b : (3^n)^2=9^n := by
      rw [←Nat.pow_mul,Nat.mul_comm n,Nat.pow_mul]
    rw [Nat.mul_assoc 4,←Nat.mul_pow] at l
    rw [Nat.mul_assoc 2,←Nat.mul_pow,Nat.mul_pow,a,Nat.mul_pow (3^n) (2^m) 2,b,
      ←Nat.pow_mul (2:Nat) m,Nat.mul_comm m 2]
    exact l
  have v : 2*2^n*2^n≤3^n*2^m := by
    by_cases k : 3^n*2^m<2*2^n*2^n
    · have := Nat.pow_lt_pow_left k (by decide : 2≠0)
      omega
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)) v

end Ternary.SorrelRare
