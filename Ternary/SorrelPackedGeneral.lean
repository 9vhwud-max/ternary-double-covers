import Ternary.SorrelMixJoint

/-! Passing from a rational power bound to a size threshold. -/
namespace Ternary.SorrelPacked
open Cycle Lift
set_option maxHeartbeats 15170000
set_option maxRecDepth 15176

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
theorem extend {A B C t : Nat} (q : A≤B) (p : C*A^t≤B^t) (s : t≤n) :
    C*A^n≤B^n := by
  have v := Nat.mul_le_mul p (Nat.pow_le_pow_left q (n-t))
  rwa [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,show t+(n-t)=n by omega] at v

theorem numeric {p q : Nat} (h : 0<q)
    (s : 2^q*(4^q)^n≤(3^q*2^p)^n) (u : p*n≤q*m) :
    2*2^n*2^n≤3^n*2^m := by
  have a (x : Nat) : (x^q)^n=(x^n)^q := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [Nat.mul_pow (3^q) (2^p) n,a 4,a 3,←Nat.pow_mul (2:Nat) p n] at s
  have v := Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))
  rw [Nat.mul_comm q m,Nat.pow_mul 2 m q,←Nat.mul_pow,←Nat.mul_pow _ ((2^m)) q] at v
  rw [Nat.mul_assoc 2,←Nat.mul_pow]
  by_cases r : 3^n*2^m<2*(2*2)^n
  · have k := Nat.pow_lt_pow_left r (show q≠0 by omega)
    exact False.elim ((Nat.not_lt_of_ge v) k)
  exact Nat.le_of_not_gt r

end Ternary.SorrelPacked
