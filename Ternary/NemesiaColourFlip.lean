import Ternary.NemesiaColourQuarter

/-! A translation between the two constant profiles swaps their fibres. -/
namespace Ternary.NemesiaColour
open Cycle Lift
set_option maxHeartbeats 20660000
set_option maxRecDepth 20666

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

theorem exchange (h : Model k X Y D (q::Q)) {a b : α} (ha : a∈X) (hb : b∈X)
    (u : arity q a=0) (w : arity q b=3) : bin q X 0=bin q X 3 := by
  apply measure h.space ha hb
  intro z hz
  obtain ⟨x,y,t⟩ := (edge_bits q a).1.mp u
  obtain ⟨j,l,r⟩ := (edge_bits q b).2.1.mp w
  have e : arity q (D a b z)=0 ↔ arity q z=3 := by
    rw [(edge_bits _ _).1,(edge_bits _ _).2.1]
    simp [is_bit h.aff 0 a ha b hb z hz,is_bit h.aff 1 a ha b hb z hz,
      is_bit h.aff 2 a ha b hb z hz,x,y,t,j,l,r]
  simp [binAt,e]

end Ternary.NemesiaColour
