import Ternary.SorrelGeneratorExpansion

/-! Nonnegative coefficients indexed by subsets. -/
namespace Ternary.SorrelOutput
open Cycle Lift
set_option maxHeartbeats 14290000
set_option maxRecDepth 14296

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
def row (I : List α) (w : Code ι α) (b : Rat) (v : Bitset) (x y : ι) :=
  if y=x then 0 else score I w b x y v

def P (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :=
  tot L (fun x => (tot L (row I w b v x))^2)

def D (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :=
  tot (pairs L) (fun e => score I w b e.1 e.2 v^2)

theorem pos (I : List α) (w : Code ι α) (L : List ι) (b : Rat) (v : Bitset) :
    0≤P I w L b v ∧ 0≤D I w L b v :=
  ⟨SorrelSum.nonneg (fun _ _ => square _),SorrelSum.nonneg (fun _ _ => square _)⟩

theorem pairsSum (I : List α) (w : Code ι α) (L : List ι) (b : Rat) :
    tot L (fun x => tot L (row I w b (emptySet I.length) x))=mass I w L (b*half) := by
  unfold mass
  rw [SorrelExchange.openPairs]
  apply SorrelSum.same
  intro x _
  apply SorrelSum.same
  intro y _
  simp only [row,SorrelGenerator.absent]

end Ternary.SorrelOutput
