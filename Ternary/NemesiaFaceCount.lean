import Ternary.NemesiaFaceEndpoints

/-! Recover the combined count of the two forbidden profiles. -/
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

theorem endpoint_count (q : Col α) (X : List α) :
    (X.filter (constantAt q)).length=bin q X 0+bin q X 3 := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rw [bin_cons,bin_cons,List.filter_cons]
    have w := (edge_bits q z).2.2
    by_cases e : arity q z=0
    · simp [w,e,ih] <;> omega
    by_cases v : arity q z=3
    · simp [w,v,ih] <;> omega
    simp [w,e,v,ih]

end Ternary.NemesiaFace
