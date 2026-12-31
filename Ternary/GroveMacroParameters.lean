import Ternary.GroveMacroCode

/-! Simultaneous matching with an explicit strict power separation. -/
namespace Ternary.GroveMacro
open Cycle Lift
set_option maxHeartbeats 9590000
set_option maxRecDepth 9596

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice)
open GroveLabels (Shift Match column)
open ForkSeat (Seat boxes)
open ForkLetters (Clears Good)
open ForkChart (Trade)
open ForkProof (Room)
variable {F A : Nat} {s : R.Key → Nat} {f : P.Key → Nat}
  {L : List (Slice R P)}
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
set_option exponentiation.threshold 1024
open ForkSolution (arity alphabet rate)

theorem slope : alphabet≤arity := by decide

theorem small : 1<alphabet := by decide

theorem many : Nonempty (Portal arity alphabet rate) := by
  obtain ⟨D,_⟩ := ForkSolution.block
  exact GroveBulk.build D (by decide) ForkSolution.twice

theorem separated : ∃ k F A : Nat, Nonempty (Portal k F A) ∧ k=2*A ∧
    2≤A ∧ 1<F ∧ F≤k ∧ (8*k*F)^51≤A^100 :=
  ⟨arity,alphabet,rate,many,ForkSolution.twice,ForkSolution.ample,
    small,slope,ForkSolution.gap⟩

end Ternary.GroveMacro
