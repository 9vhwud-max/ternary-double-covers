import Ternary.SorrelContrastFlat

/-! The total price of the two-letter expansion. -/
namespace Ternary.SorrelFiber
open Cycle Lift
set_option maxHeartbeats 14210000
set_option maxRecDepth 14216

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelTravel (Pay tri)
open SorrelTruncate (avoid allow)
open SorrelTests (Cost test)

open SorrelLift (twist side localQ mult unitPrice)
open SorrelContrast (same xi live pay plusFee minusFee)
open SorrelWitness (edgeSign free)
omit [DecidableEq ι] in
theorem piece (b p : Rat) (x y z : Letter) :
    localQ b (1+2*p) x y z =
      b^2*p*edgeSign x y z+
      half*(live 0 x y z*pay b (b^2*p) 0 x y z+
        live 1 x y z*pay b (b^2*p) 1 x y z+
        live 2 x y z*pay b (b^2*p) 2 x y z) := by
  rw [SorrelLift.localSplit,SorrelContrast.split,SorrelContrast.split,
    SorrelContrast.split,←Rat.add_mul,←Rat.add_mul,SorrelContrast.count]

theorem price (h : 1≤b) (u : a≤b) :
    0≤b-a ∧ 0≤plusFee b ∧ 0≤minusFee b := by
  have p := pOne h 2
  exact ⟨(Rat.le_iff_sub_nonneg _ _).mp u,
    Rat.mul_nonneg (square _) SorrelPanel.positive,
    Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp p) SorrelPanel.positive⟩

theorem bill (b r : Rat) : b-r+plusFee b+minusFee b=b^2-r := by
  have q := halves
  unfold plusFee minusFee
  grind

end Ternary.SorrelFiber
