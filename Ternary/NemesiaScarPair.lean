import Ternary.NemesiaScarDeficit

/-! Every used side is then a pair. -/
namespace Ternary.NemesiaScar
open Cycle Lift
set_option maxHeartbeats 20680000
set_option maxRecDepth 20686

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
open NemesiaPayment

theorem doubled (h : Model k X Y D (q::Q)) (hz : z∈X)
    (e : arity q z=0) (w : bin q X 3=0) : Pairs q Y := by
  intro y hy
  rcases h.good y hy q List.mem_cons_self with a|a
  · have m : 0<bin q Y 1 :=
      List.length_filter_pos_iff.mpr ⟨y,hy,decide_eq_true a⟩
    rw [no_singleton h hz e w] at m
    contradiction
  exact a

end Ternary.NemesiaScar
