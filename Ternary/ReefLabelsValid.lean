import Ternary.ReefLabelsPlan

/-! Physical continuations and gain counts on the indexed board. -/
namespace Ternary.ReefLabels
open Cycle Lift
set_option maxHeartbeats 9870000
set_option maxRecDepth 9876

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
theorem ready (L : Coloring X M) (x : X.board.Key) : Maskedowl.ready (plan L) x := by
  apply ForkChart.works (X.sound x).trade
  exact (gain L x).symm

theorem valid (L : Coloring X M) : Valid (plan L) := by
  refine ⟨X.board.len,X.board.tile,?_,fun x _ => ready L x⟩
  exact fun x _ => ⟨(X.sound x).distinct,fun y _ => X.board.all y⟩

end Ternary.ReefLabels
