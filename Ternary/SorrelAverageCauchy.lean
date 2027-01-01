import Ternary.SorrelExchangeEdges

/-! A quadratic bound without division by the number of positions. -/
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
theorem point (x y u v : Rat) :
    2*((x*y)*(u*v))≤x^2*v^2+y^2*u^2 := by
  have h := square (x*v-y*u)
  rw [show x^2*v^2+y^2*u^2=2*((x*y)*(u*v))+(x*v-y*u)^2 by grind]
  exact Rat.add_le_add_left (c:=2*((x*y)*(u*v))) |>.mpr h |>
    fun s => by simpa only [Rat.add_zero] using s

theorem cauchy (L : List ι) (f g : ι → Rat) :
    (tot L (fun x => f x*g x))^2 ≤
      tot L (fun x => f x^2)*tot L (fun x => g x^2) := by
  apply Rat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  rw [show ∀ a b : Rat, 2*(a*b)=a*b+b*a by intros; grind]
  rw [show ∀ x : Rat, x^2=x*x by intros; grind]
  rw [SorrelExchange.times, SorrelExchange.times, SorrelExchange.times]
  rw [←SorrelSum.scale,←SorrelSum.plus]
  apply SorrelSum.mono
  intro x _
  rw [←SorrelSum.scale,←SorrelSum.plus]
  exact SorrelSum.mono (fun y _ => point (f x) (g x) (f y) (g y))

theorem mean (L : List ι) (f : ι → Rat) :
    (tot L f)^2 ≤ L.length*tot L (fun x => f x^2) := by
  simpa only [Rat.one_mul,show (1:Rat)^2=1 by decide,SorrelSum.constant,Rat.mul_one]
    using cauchy L (fun _ => 1) f

end Ternary.SorrelAverage
