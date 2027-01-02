import Ternary.NemesiaUniformUnit

/-! Add the three disjoint omission prices. -/
namespace Ternary.NemesiaUniform
open Cycle Lift
set_option maxHeartbeats 20640000
set_option maxRecDepth 20646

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

theorem three (u : Proper (q::Q) X) (h : Pairs q X)
    (g : Grid 2 (q::Q) X) : 3*2^Q.length≤X.length := by
  have p (t : Fin 3) : 2^Q.length+(X.filter (q t)).length≤X.length := by
    have e := split_count X (q t)
    have w := unit_price u h g t
    omega
  have a := p 0
  have b := p 1
  have c := p 2
  have m := pair_count h
  unfold incidences at m
  omega

end Ternary.NemesiaUniform
