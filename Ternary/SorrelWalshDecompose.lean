import Ternary.SorrelWalshPieces

/-! Separating the constant term from ordered pairs. -/
namespace Ternary.SorrelWalsh
open Cycle Lift
set_option maxHeartbeats 13840000
set_option maxRecDepth 13846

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
theorem split (I : List α) (d : L.Nodup) (w : Code ι α) (f : ι → Rat) (v : List Slot) :
    W I L w f v^2=tot L (fun x => f x^2)+off I L w f v := by
  unfold W off
  let r := fun x => f x*row I (w x) v
  rw [show ∀ z : Rat, z^2=z*z by intro z; grind,SorrelExchange.times]
  rw [SorrelExchange.diagonal d (fun e => r e.1*r e.2)]
  dsimp only [r]
  rw [diag]
  congr 1
  apply SorrelSum.same
  intro e _
  unfold edge
  rw [← SorrelPhase.linear]
  grind

theorem edgeUnit {f : ι → Rat} (p : ∀ x∈L, Bound (f x) 1) (s : e∈pairs L) :
    Bound (edge f e) 1 := by
  obtain ⟨a,b,_⟩ := good s
  simpa only [Rat.mul_one,edge] using (p _ a).mul (p _ b)

omit [DecidableEq ι] in
theorem diagBound {f : ι → Rat} (p : ∀ x∈L, Bound (f x) 1) :
    (tot L (fun x => f x^2))^2 ≤ (L.length : Rat)^2 := by
  apply powerLe (SorrelSum.nonneg fun x _ => square (f x))
  have h := SorrelSum.cap (L:=L) (f:=fun x => (f x)^2)
    (fun x t => (p x t).sq)
  simpa only [oneP,Rat.mul_one] using h

end Ternary.SorrelWalsh
