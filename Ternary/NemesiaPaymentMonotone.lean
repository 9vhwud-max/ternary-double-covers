import Ternary.NemesiaColourFlip

/-! A used profile can never outnumber its ambient profile. -/
namespace Ternary.NemesiaPayment
open Cycle Lift
set_option maxHeartbeats 20670000
set_option maxRecDepth 20676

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
open NemesiaFace
open NemesiaColour

theorem bin_le (s : Y.Sublist X) (q : Col α) (i : Nat) : bin q Y i≤bin q X i :=
  (s.filter _).length_le

theorem clear (u : Proper (q::Q) Y) {i : Nat} (e : i ≠ 1) (g : i ≠ 2) :
    bin q Y i=0 := by
  apply Nat.eq_zero_of_not_pos
  intro v
  obtain ⟨z,hz,a⟩ := List.length_filter_pos_iff.mp v
  have w := u z hz q List.mem_cons_self
  have b : arity q z=i := of_decide_eq_true a
  omega

end Ternary.NemesiaPayment
