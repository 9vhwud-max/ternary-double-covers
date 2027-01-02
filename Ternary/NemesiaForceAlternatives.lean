import Ternary.NemesiaForceSum

/-! Either one-sided omissions or the three-section bill pays the full target. -/
namespace Ternary.NemesiaForce
open Cycle Lift
set_option maxHeartbeats 20700000
set_option maxRecDepth 20706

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
open NemesiaScar
open NemesiaMatching

theorem two_routes (h : Model 2 X Y D (q::Q)) (hz : z∈X)
    (e : arity q z=0) (size : X.length≤2*2^((q::Q).length))
    (s : ∀ t, 3*(X.filter (q t)).length≤4*(Y.filter (q t)).length) :
    4*Y.length=3*X.length := by
  have b := usable h hz e
  by_cases w : bin q X 3=0
  · have u := three h.good (doubled h hz e w) h.grid
    rw [List.length_cons,Nat.pow_succ] at size
    omega
  have u := truncate h hz e (Nat.pos_of_ne_zero w)
  have v := add_slices h s
  omega

end Ternary.NemesiaForce
