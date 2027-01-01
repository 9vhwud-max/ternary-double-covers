import Ternary.SorrelProfilePositive

/-! Linearity and summation over a list of occurrences. -/
namespace Ternary.SorrelProfile
open Cycle Lift
set_option maxHeartbeats 14950000
set_option maxRecDepth 14956

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
theorem plus (f g : Point n → Rat) :
    avg (fun y => f y+g y)=avg f+avg g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,avg,ih,ih,ih]
    grind

theorem scale (f : Point n → Rat) (a : Rat) :
    avg (fun y => a*f y)=a*avg f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,ih,ih,ih]
    grind

theorem swap (L : List ι) (F : Point n → ι → Rat) :
    avg (fun y => tot L (F y))=tot L (fun e => avg (fun y => F y e)) := by
  induction L with
  | nil => exact constant n 0
  | cons i L ih =>
    simp only [SorrelSum.cons]
    rw [plus,ih]

end Ternary.SorrelProfile
