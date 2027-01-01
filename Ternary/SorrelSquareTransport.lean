import Ternary.SorrelGramOff

/-! Generating the triple term by subset size. -/
namespace Ternary.SorrelSquare
open Cycle Lift
set_option maxHeartbeats 14320000
set_option maxRecDepth 14326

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

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelLift (twist side localQ)
open SorrelRim (whole)
open SorrelShape (mass)
open SorrelTravel (tri Pay)
open SorrelThin (flux)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelGenerator (score)
variable [DecidableEq ι]
open SorrelOutput (row P D)
open SorrelGram (two)
theorem transport (n : Nat) (s : Rat) (L : List ι) (F : Bitset → Pay ι) :
    evalQ n (fun v => tri L (F v)) s=
      tri L (fun x e => evalQ n (fun v => F v x e) s) := by
  unfold evalQ tri
  simp only [←SorrelSum.scale]
  rw [swap]
  apply SorrelSum.same
  intro e _
  rw [swap]
  apply SorrelSum.same
  intro x _
  by_cases k : fresh x e
  · simp only [k,ite_true]
  simp only [k,ite_false,Rat.mul_zero,SorrelSum.zero]

theorem kernelSum (I : List α) (w : Code ι α) (L : List ι) (b s : Rat) :
    evalQ I.length (fun v => tri L (two I w b v)) s=tri L (whole I w b s) := by
  rw [transport I.length s L (two I w b)]
  apply SorrelTravel.same
  exact fun x e => SorrelGenerator.generate I w b s x e

end Ternary.SorrelSquare
