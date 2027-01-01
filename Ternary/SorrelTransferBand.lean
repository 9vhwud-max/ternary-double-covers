import Ternary.SorrelPriceStep

/-! A bound using only a band of positive orders. -/
namespace Ternary.SorrelTransfer
open Cycle Lift
set_option maxHeartbeats 14420000
set_option maxRecDepth 14426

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
open SorrelPrice (moment reject)
variable {L : List ι} {u f g : ι → Rat} {R : Nat}
def Band (L : List ι) (u f : ι → Rat) (R : Nat) (a : Rat) :=
  ∀ j, R≤j → j≤2*R → Bound (moment L u f j) a

theorem propagate (h : Band L u f R a) (p : 0≤a) (r t j : Nat)
    (l : R≤j+t) (v : j+r+t≤2*R) :
    Bound (reject L u f r t j) (3^(r+t)*a) := by
  induction r generalizing t j with
  | zero =>
    rw [SorrelPrice.noneLeft]
    exact Bound.zero.weaken (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) p)
  | succ r ih =>
    induction t generalizing j with
    | zero =>
      rw [SorrelPrice.noneRight]
      have s := Rat.mul_le_mul_of_nonneg_right
        (pOne (by decide : (1:Rat)≤3) (r+1+0)) p
      rw [Rat.one_mul] at s
      exact (h j (by omega) (by omega)).weaken s
    | succ t sh =>
      have c := ih (t+1) j l (by omega)
      have e := ih (t+1) (j+1) (by omega) (by omega)
      have y := sh (j+1) (by omega) (by omega)
      rw [show r+1+t=r+(t+1) by omega] at y
      have k := SorrelPrice.three c e y
      rw [SorrelPrice.step,show r+1+(t+1)=r+(t+1)+1 by omega,Rat.pow_succ,
        Rat.mul_comm ((3:Rat)^(r+(t+1))),Rat.mul_assoc]
      exact k

end Ternary.SorrelTransfer
