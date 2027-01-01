import Ternary.SorrelWitnessFree

/-! Exponential cost of the signed channel. -/
namespace Ternary.SorrelWitness
open Cycle Lift
set_option maxHeartbeats 14180000
set_option maxRecDepth 14186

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
open SorrelTests (Cost test)
theorem freeCost (h : Sep I w L) (d : L.Nodup) :
    Cost L (free I w) (9*rate^I.length) := by
  intro f g p r
  rw [identity]
  exact SorrelScatter.cancel h d (fun x _ => p x) (fun e _ => r e)

theorem growth (h : Sep (I++[i]) w L) (d : L.Nodup) :
    Cost L (fun x e => edgeSign (w x i) (w e.1 i) (w e.2 i)*free I w x e)
      (9*rate^(I.length+1)) := by
  have r := SorrelTruncate.move (J:=[]) h
  rw [List.append_nil] at r
  have s := freeCost r d
  have eq : free (i::I) w = fun x e =>
      edgeSign (w x i) (w e.1 i) (w e.2 i)*free I w x e := by
    funext x e
    unfold free
    rw [SorrelProduct.cons]
  rw [eq,List.length_cons] at s
  exact s

end Ternary.SorrelWitness
