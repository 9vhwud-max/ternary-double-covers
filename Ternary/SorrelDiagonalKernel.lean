import Ternary.SorrelOutputFloor

/-! The generating function on a repeated index. -/
namespace Ternary.SorrelDiagonal
open Cycle Lift
set_option maxHeartbeats 14300000
set_option maxRecDepth 14306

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
omit [DecidableEq ι] in
theorem exchange (n : Nat) (U : List β) (F : β → Bitset → Rat) (s : Rat) :
    evalQ n (fun v => tot U fun x => F x v) s =
      tot U (fun x => evalQ n (F x) s) := by
  unfold evalQ
  simp only [←SorrelSum.scale]
  rw [swap]

def diagRadius (b s : Rat) := (b*half)^2*(1+s)

omit [DecidableEq ι] in
theorem localId (I : List α) (w : Code ι α) (b s : Rat) (x y : ι) :
    evalQ I.length (fun v => score I w b x y v^2) s =
      kernel I (w x) (w y) (diagRadius b s) := by
  simp only [show ∀ x : Rat, x^2=x*x by intro x; grind]
  rw [SorrelGenerator.generate I w b s x (y,y)]
  simp only [whole,SorrelLift.diagonal,kernel,diagRadius]

end Ternary.SorrelDiagonal
