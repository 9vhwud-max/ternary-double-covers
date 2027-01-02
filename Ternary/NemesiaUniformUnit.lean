import Ternary.NemesiaSplitOmit

/-! Apply the odd-cover bound to a single omission. -/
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

theorem to_odd (e : Grid 1 Q X) : Odd Q X := by
  induction Q generalizing X with
  | nil =>
    change X.length=1 at e
    change X.length%2=1
    omega
  | cons q Q ih =>
    rw [Odd,level]
    exact fun t => ih (section_at e t)

theorem unit_price (u : Proper (q::Q) X) (h : Pairs q X)
    (g : Grid 2 (q::Q) X) (t : Fin 3) :
    2^Q.length≤(X.filter (fun z => !q t z)).length :=
  odd_lower (tail_good u _) (to_odd (omission h g t))

end Ternary.NemesiaUniform
