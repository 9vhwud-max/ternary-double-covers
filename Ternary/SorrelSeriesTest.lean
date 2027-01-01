import Ternary.SorrelProductSettings

/-! Joint column scores on words. -/
namespace Ternary.SorrelSeries
open Cycle Lift
set_option maxHeartbeats 13770000
set_option maxRecDepth 13776

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
theorem twice (I : List α) (D : List β) (f g : α → β → Rat) :
    across (fun i z => f i z*g i z) I D =
      across f I D*across g I D := by
  induction I generalizing D with
  | nil => simp [across]
  | cons i I ih =>
    cases D with
    | nil => simp [across]
    | cons z D => rw [across,across,across,ih]; grind

theorem unit (I : List α) (D : List β) (f : α → β → Rat)
    (u : ∀ i t, Bound (f i t) 1) : Bound (across f I D) 1 := by
  induction I generalizing D with
  | nil => exact Bound.nonneg (by decide : (0:Rat)≤1)
  | cons i I ih =>
    cases D with
    | nil => exact Bound.nonneg (by decide : (0:Rat)≤1)
    | cons z D =>
      rw [across]
      simpa only [Rat.mul_one] using (u i z).mul (ih D)

theorem mass (I : List α) (U : List β) (f g : α → β → Rat) :
    tot (words U I.length) (fun D => across f I D*across g I D) =
    prodQ I (fun i => tot U (fun t => f i t*g i t)) := by
  simp only [←twice]
  exact SorrelProduct.expand I U (fun i t => f i t*g i t)

end Ternary.SorrelSeries
