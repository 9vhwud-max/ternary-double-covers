import Ternary.SorrelMatchGap

/-! The squared norm of the total residual. -/
namespace Ternary.SorrelMatch
open Cycle Lift
set_option maxHeartbeats 13980000
set_option maxRecDepth 13986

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

variable {f g k : α → β → Rat} {V : List β}
open SorrelPanel (letters half halves)
open SorrelCap (energy)
open SorrelRestrict (cost keep avg)
open SorrelStretch (inner col uniform)
theorem combo (I : List α) (L : List ι) (a : Rat) (f : ι → List Slot → Rat) :
    tot L (fun x => tot L (fun y => inner I a (f x) (f y))) =
      tot (words alphabet I.length) (fun v =>
        across (fun _ => cost a) I v * (tot L (fun x => f x v))^2) := by
  unfold inner
  conv =>
    lhs
    arg 2
    ext x
    rw [swap]
  rw [swap]
  apply SorrelSum.same
  intro v _
  rw [show ∀ x : Rat, x^2=x*x by intro x; grind,SorrelExchange.times,←SorrelSum.scale]
  apply SorrelSum.same
  intro x _
  rw [←SorrelSum.scale]

theorem positive (I : List α) (L : List ι) (f : ι → List Slot → Rat)
    (p : 0≤a) (r : a≤1) :
    0≤tot L (fun x => tot L (fun y => inner I a (f x) (f y))) := by
  rw [combo]
  exact SorrelSum.nonneg fun _ _ => Rat.mul_nonneg
    (SorrelCollision.nonneg _ _ (fun _ t => SorrelRestrict.nonneg p r t)) (square _)

end Ternary.SorrelMatch
