import Ternary.SorrelEchoCharge

/-! Pair and setting cardinalities. -/
namespace Ternary.SorrelCollapse
open Cycle Lift
set_option maxHeartbeats 13860000
set_option maxRecDepth 13866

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
theorem card (d : L.Nodup) :
    (L.length : Rat)^2=L.length+((pairs L).length : Rat) := by
  have h := SorrelExchange.diagonal d (fun _ => 1)
  simp only [SorrelSum.constant,Rat.mul_one] at h
  rw [show (L.length : Rat)^2=(L.length : Rat)*L.length by grind]
  exact h

theorem cap (d : L.Nodup) :
    ((pairs L).length : Rat)≤(L.length : Rat)^2 := by
  rw [card d]
  have h : 0≤(L.length : Rat) := Rat.natCast_nonneg
  grind

theorem settings (n : Nat) : ((words alphabet n).length : Rat)=4^n := by
  rw [SorrelProduct.cardinal,Rat.natCast_pow]
  rfl

end Ternary.SorrelCollapse
