import Ternary.SorrelLineCover

/-! Linear sums over distinct ordered triples. -/
namespace Ternary.SorrelTravel
open Cycle Lift
set_option maxHeartbeats 14150000
set_option maxRecDepth 14156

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
abbrev Pay (ι : Type) := ι → ι×ι → Rat

def tri (L : List ι) (F : Pay ι) :=
  tot (pairs L) fun e => tot L fun x => if fresh x e then F x e else 0

theorem same {F G : Pay ι} (h : ∀ x e, F x e=G x e) :
    tri L F=tri L G := by
  rw [show F=G by funext x e; exact h x e]

theorem add (L : List ι) (F G : Pay ι) :
    tri L (fun x e => F x e+G x e)=tri L F+tri L G := by
  unfold tri
  rw [←SorrelSum.plus]
  apply SorrelSum.same
  intro e _
  rw [←SorrelSum.plus]
  apply SorrelSum.same
  intro x _
  split <;> simp only [Rat.zero_add]

theorem scale (L : List ι) (b : Rat) (F : Pay ι) :
    tri L (fun x e => b*F x e)=b*tri L F := by
  unfold tri
  rw [←SorrelSum.scale]
  apply SorrelSum.same
  intro e _
  rw [←SorrelSum.scale]
  apply SorrelSum.same
  intro x _
  split <;> simp only [Rat.mul_zero]

end Ternary.SorrelTravel
