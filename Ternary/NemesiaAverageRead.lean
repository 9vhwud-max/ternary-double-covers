import Ternary.NemesiaAverageSum

/-! Record the four possible sizes separately. -/
namespace Ternary.NemesiaAverage
open Cycle Lift
set_option maxHeartbeats 20590000
set_option maxRecDepth 20596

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

def binAt (q : Col α) (i : Nat) (z : α) := decide (arity q z=i)
def bin (q : Col α) (X : List α) (i : Nat) := (X.filter (binAt q i)).length

theorem bin_cons (q : Col α) (X : List α) (z : α) (i : Nat) :
    bin q (z::X) i = (if arity q z=i then 1 else 0)+bin q X i := by
  by_cases e : arity q z=i <;> simp [bin,binAt,e,Nat.add_comm]

theorem range_three (q : Col α) (z : α) : arity q z≤3 := by
  unfold arity
  cases q 0 z <;> cases q 1 z <;> cases q 2 z <;> decide

end Ternary.NemesiaAverage
