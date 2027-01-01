import Ternary.SorrelGramMain

/-! The remaining two indices range over ordered pairs. -/
namespace Ternary.SorrelGram
open Cycle Lift
set_option maxHeartbeats 14310000
set_option maxRecDepth 14316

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
def two (I : List α) (w : Code ι α) (b : Rat) (v : Bitset) (x : ι) (e : ι×ι) :=
  score I w b x e.1 v * score I w b x e.2 v

theorem off (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :
    tot L (fun x => tot (pairs L) (fun e => row I w b v x e.1*row I w b v x e.2)) =
      tri L (two I w b v) := by
  rw [SorrelTravel.exchange]
  apply SorrelSum.same
  intro x _
  apply SorrelSum.same
  intro e _
  simp only [row,two,SorrelHolder.fresh]
  grind

theorem split (I : List α) (w : Code ι α) (d : L.Nodup) (b : Rat) (v : Bitset) :
    P I w L b v=D I w L b v+tri L (two I w b v) := by
  unfold P
  simp only [sq d]
  rw [SorrelSum.plus,main,off]

end Ternary.SorrelGram
