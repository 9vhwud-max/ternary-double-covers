import Ternary.SorrelTruncateSeparate

/-! Testing against independent vertex and pair weights. -/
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
def test (L : List ι) (F : Pay ι) (f : ι → Rat) (g : ι×ι → Rat) :=
  tri L (fun x e => F x e*(f x*g e))

def Cost (L : List ι) (F : Pay ι) (a : Rat) :=
  ∀ (f : ι → Rat) (g : ι×ι → Rat), (∀ x, Bound (f x) 1) →
    (∀ e, Bound (g e) 1) → Bound (test L F f g) a

variable {F G : Pay ι}

theorem raw (h : Cost L F a) : Bound (tri L F) a := by
  have r := h (fun _ => 1) (fun _ => 1) (fun _ => Bound.nonneg (by decide))
    (fun _ => Bound.nonneg (by decide))
  simpa only [test,Rat.mul_one] using r

theorem add (h : Cost L F a) (s : Cost L G b) :
    Cost L (fun x e => F x e+G x e) (a+b) := by
  intro f g p r
  have y := (h f g p r).add (s f g p r)
  unfold test at y ⊢
  simpa only [Rat.add_mul,SorrelTravel.add] using y

end Ternary.SorrelTests
