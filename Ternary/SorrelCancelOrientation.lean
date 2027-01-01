import Ternary.SorrelTriplePull

/-! Recovering absolute values by edge weights. -/
namespace Ternary.SorrelCancel
open Cycle Lift
set_option maxHeartbeats 14090000
set_option maxRecDepth 14096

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
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)
open SorrelGradient (phase row sign2 sign3)
open SorrelPhase (atom dot)
variable [DecidableEq ι]
open SorrelWalsh (W off edge)

open SorrelPanel (half halves)
open SorrelShape (mass)
open SorrelUniform (mag sample)
open SorrelTilt (dist)
open SorrelAxis (base chip rate)
open SorrelTilt (total)
open SorrelHolder (freshSum)
open SorrelWeight (correction)

def orient (x : Rat) : Rat := if x≤0 then -1 else 1

theorem size (x : Rat) : Bound (orient x) 1 := by
  unfold orient Bound
  split <;> grind

theorem product (x : Rat) : orient x*x=mag x := by
  unfold orient mag
  split <;> grind

def cost (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) :=
  tot (pairs L) (fun e => dist I w half e*mag (freshSum I L w f e))

theorem fold (I : List α) (L : List ι) (w : Code ι α) (f : ι → Rat) :
    cost I L w f=SorrelScatter.signed I L w f (fun e => orient (freshSum I L w f e)) := by
  simp only [cost,SorrelScatter.signed,product]

end Ternary.SorrelCancel
