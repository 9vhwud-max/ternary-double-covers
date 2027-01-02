import Ternary.NemesiaStageSlice

/-! Every positive proper cover needs sufficiently many ambient parameters. -/
namespace Ternary.NemesiaSpan
open Cycle Lift
set_option maxHeartbeats 20580000
set_option maxRecDepth 20586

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

theorem floor_size (h : Model k X Y D Q) :
    k*2^Q.length≤X.length := by
  induction Q generalizing X Y with
  | nil =>
    have e := h.sub.length_le
    have z : Y.length=k := h.grid
    simpa [z] using e
  | cons q Q ih =>
    have e := ih (cut_model h 0)
    rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,←halve h 0,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ e

end Ternary.NemesiaSpan
