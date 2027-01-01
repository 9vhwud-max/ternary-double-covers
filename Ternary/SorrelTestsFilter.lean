import Ternary.SorrelTestsLinear

/-! Rules for common restrictions and separable factors. -/
namespace Ternary.SorrelTests
open Cycle Lift
set_option maxHeartbeats 14170000
set_option maxRecDepth 14176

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
variable {F : Pay ι}

theorem scale (h : Cost L F a) (s : Bound b c) :
    Cost L (fun x e => b*F x e) (c*a) := by
  intro f g p r
  have y := s.mul (h f g p r)
  unfold test at y ⊢
  simpa only [Rat.mul_assoc,SorrelTravel.scale] using y

theorem window {p : ι → Bool} (h : Cost (L.filter p) F a) :
    Cost L (fun x e => allow p x e*F x e) a := by
  intro f g j k
  unfold test
  simp only [Rat.mul_assoc,SorrelTruncate.restrict]
  exact h f g j k

theorem absorb (h : Cost L F a) {u : ι → Rat} {v : ι×ι → Rat}
    (s : ∀ x, Bound (u x) 1) (t : ∀ e, Bound (v e) 1) :
    Cost L (fun x e => (u x*v e)*F x e) a := by
  intro f g j k
  have z := h (fun x => u x*f x) (fun e => v e*g e)
    (fun x => by simpa only [Rat.mul_one] using (s x).mul (j x))
    (fun e => by simpa only [Rat.mul_one] using (t e).mul (k e))
  unfold test at z ⊢
  rw [SorrelTravel.same (G:=fun x e => F x e*(u x*f x*(v e*g e)))]
  · exact z
  intros; grind

end Ternary.SorrelTests
