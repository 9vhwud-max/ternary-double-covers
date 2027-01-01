import Ternary.SorrelReductionMoments

/-! Two real evaluations suffice for a nonnegative coefficient array. -/
namespace Ternary.SorrelReduction
open Cycle Lift
set_option maxHeartbeats 14460000
set_option maxRecDepth 14466

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
def bill (n m : Nat) (V : Bitset → Rat) (b X : Rat) :=
  cap^m*(b^n*evalQ n V ((b⁻¹)^4))+
    cap^(96*m)*((X^n)⁻¹*evalQ n V (X^4))

theorem evaluations (p : 0<k) (n m : Nat) (h : ∀ v, 0≤V v) :
    probe (sets n) (weight k n) V (96*m) ≤ bill n m V (k^m) ((k^m)^384) := by
  have s := summed p n m h
  rw [SorrelDemand.negative,SorrelDemand.momentId,show 4*(96*m)=m*384 by omega,pMul k m 384] at s
  exact s

end Ternary.SorrelReduction
