import Ternary.SorrelLiftSplit

/-! Sign table on a two-letter survivor set. -/
namespace Ternary.SorrelContrast
open Cycle Lift
set_option maxHeartbeats 14200000
set_option maxRecDepth 14206

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable  {w : Code ι α} {x y z : ι} {e q : ι×ι}

open SorrelHolder (fresh)
open SorrelTags (Sep)
open SorrelPanel (half halves letters)
open SorrelGradient (cross sign3)
open SorrelAxis (rate)
variable {J : List α} {p : Rat} {i : α}
open SorrelWitness (edgeSign free)
open SorrelLift (twist side localQ mult unitPrice)
def xi (t x : Letter) : Rat := if x=t+1 then 1 else -1

def same (y z : Letter) : Rat := if y=z then 1 else 0

def live (t x y z : Letter) : Rat := if t≠x ∧ t≠y ∧ t≠z then 1 else 0

theorem price : ∀ t x : Letter, Bound (xi t x) 1 := by
  intro t x
  unfold Bound xi
  split <;> grind

theorem samePrice (y z : Letter) : Bound (same y z) 1 := by
  unfold Bound same
  split <;> grind

theorem xiRule : ∀ t x y : Letter, t≠x → t≠y →
    xi t x * xi t y = if x=y then 1 else -1 := by decide +kernel

theorem count : ∀ x y z : Letter,
    live 0 x y z + live 1 x y z + live 2 x y z = mult x y z := by decide +kernel

end Ternary.SorrelContrast
