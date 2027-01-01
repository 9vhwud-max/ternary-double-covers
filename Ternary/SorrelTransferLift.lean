import Ternary.SorrelTransferBand

/-! A filter estimate from a matched total mass. -/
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
def probe (L : List ι) (u f : ι → Rat) (R : Nat) :=
  tot L (fun v => pass R R (u v)*f v)

theorem lift (h : Band L u f R a) (p : 0≤a) (q : tot L f=0) :
    Bound (probe L u f R) (9^R*a) := by
  have v := propagate h p R R 0 (by omega) (by omega)
  rw [show R+R=2*R by omega,pMul,show (3:Rat)^2=9 by decide +kernel] at v
  have k : reject L u f R R 0=tot L f-probe L u f R := by
    unfold reject probe
    rw [←SorrelSum.minus]
    apply SorrelSum.same
    intro x _
    rw [Rat.pow_zero]
    grind
  rw [k,q] at v
  have w := v.neg
  rwa [show -(0-probe L u f R)=probe L u f R by grind] at w

end Ternary.SorrelTransfer
