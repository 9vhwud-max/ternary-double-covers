import Ternary.SorrelMaskIdentity

/-! Recovering both integer quotas from one balanced pair. -/
namespace Ternary.SorrelLine
open Cycle Lift
set_option maxHeartbeats 14140000
set_option maxRecDepth 14146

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
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)
open SorrelAbsolute (rho gain matchRate)
open SorrelCancel (cost)
open SorrelHolder (fresh)
open SorrelMask (classSize)
def Thick (I : List α) (w : Code ι α) (L : List ι) (e : ι×ι) :=
  ∀ u : Rat, u=1 ∨ u= -1 → 5*(L.length-2)≤16*classSize I w L e u

theorem thick (d : L.Nodup) (h : e∈pairs L)
    (p : 8*mag (freshSum I L w (fun _ => 1) e) ≤ 3*((L.length : Rat)-2)) :
    Thick I w L e := by
  intro u s
  have g := SorrelMask.identity d h I w u s
  have q := SorrelUniform.take (freshSum I L w (fun _ => 1) e)
  have r : 5*((L.length : Rat)-2)≤16*(classSize I w L e u : Rat) := by
    unfold Bound at q
    rcases s with rfl|rfl <;> grind
  have v : 5*L.length ≤ 16*classSize I w L e u + 10 := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,
      Rat.natCast_ofNat,Rat.natCast_ofNat]
    grind
  omega

end Ternary.SorrelLine
