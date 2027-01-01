import Ternary.SorrelAverageCauchy

/-! A rational fourth-moment interpolation. -/
namespace Ternary.SorrelAverage
open Cycle Lift
set_option maxHeartbeats 13750000
set_option maxRecDepth 13756

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
theorem fourth (L : List ι) (h f : ι → Rat) :
    (tot L (fun x => (h x)^3*f x))^4 ≤
      (tot L (fun x => h x^4))^3*tot L (fun x => f x^4) := by
  have u := cauchy L (fun x => h x^2) (fun x => h x*f x)
  have v := cauchy L (fun x => h x^2) (fun x => f x^2)
  simp only [show ∀ a b : Rat, a^2*(a*b)=a^3*b by intros; grind,
    show ∀ a : Rat, (a^2)^2=a^4 by intros; grind,mulP] at u
  simp only [show ∀ a : Rat, (a^2)^2=a^4 by intros; grind] at v
  have j := powerLe (square _) u 2
  rw [mulP] at j
  have k := Rat.mul_le_mul_of_nonneg_left v
    (square (tot L fun x => h x^4))
  have r := Rat.le_trans j k
  rw [show ∀ a : Rat, (a^2)^2=a^4 by intros; grind,
    show ∀ a b : Rat, a^2*(a*b)=a^3*b by intros; grind] at r
  exact r

end Ternary.SorrelAverage
