import Ternary.NemesiaUniformThree

/-! A constant reading means size zero or size three. -/
namespace Ternary.NemesiaFace
open Cycle Lift
set_option maxHeartbeats 20650000
set_option maxRecDepth 20656

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}
open NemesiaLayer
open NemesiaShift
open NemesiaTest
open NemesiaRestrict
open NemesiaHalves
open NemesiaStage
open NemesiaSpan
open NemesiaAverage
open NemesiaPair
open NemesiaParity
open NemesiaProject
open NemesiaSplit
open NemesiaUniform

theorem edge_bits (q : Col α) (z : α) :
    (arity q z=0 ↔ q 0 z=false ∧ q 1 z=false ∧ q 2 z=false) ∧
    (arity q z=3 ↔ q 0 z=true ∧ q 1 z=true ∧ q 2 z=true) ∧
    (constantAt q z=true ↔ arity q z=0 ∨ arity q z=3) := by
  unfold arity constantAt
  cases q 0 z <;> cases q 1 z <;> cases q 2 z <;> decide

end Ternary.NemesiaFace
