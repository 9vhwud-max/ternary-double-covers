import Ternary.NemesiaSpanFloor

/-! At equality every unused parameter fails in at least one column. -/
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

theorem tight (h : Model k X Y D Q) (b : X.length≤k*2^Q.length) :
    Grid k Q X := by
  induction Q generalizing X Y with
  | nil =>
    change X.length=k
    have e := floor_size h
    simp at b e
    omega
  | cons q Q ih =>
    rw [Grid,level]
    intro t
    apply ih (cut_model h t)
    have e := halve h t
    rw [List.length_cons,Nat.pow_succ,← Nat.mul_assoc] at b
    omega

end Ternary.NemesiaSpan
