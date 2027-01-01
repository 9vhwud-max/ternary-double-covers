import Ternary.SorrelUniformMagnitude

/-! The sampled bound in terms of dimension alone. -/
namespace Ternary.SorrelUniform
open Cycle Lift
set_option maxHeartbeats 14000000
set_option maxRecDepth 14006

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
def sample (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) (e : ι×ι) :=
  mag (W I L w f (word I w e))

theorem norm (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    tot (pairs L) (fun e => sample I L w f e^4)
      ≤ 12*(L.length : Rat)^2*4^I.length := by
  simp only [sample,raise]
  exact SorrelFourth.samples h d p

theorem simpleNorm (h : Sep I w L) (d : L.Nodup) {f : ι → Rat}
    (p : ∀ x∈L, Bound (f x) 1) :
    tot (pairs L) (fun e => sample I L w f e^4) ≤ 48*9^I.length := by
  have r := powerLe (Rat.natCast_nonneg (a:=L.length)) (SorrelCap.simple h d) 2
  have b := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r (by decide : (0:Rat)≤12))
    (Rat.pow_nonneg (n:=I.length) (by decide : (0:Rat)≤4))
  refine Rat.le_trans (norm h d p) (Rat.le_trans b ?_)
  rw [mulP _ _ 2,←pMul,Nat.mul_comm I.length 2,pMul,
    show (9:Rat)=(1+half)^2*4 by decide +kernel,mulP _ _ I.length]
  grind

end Ternary.SorrelUniform
