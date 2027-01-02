import Ternary.NemesiaProjectPrices

/-! Odd multiplicity at every word forces the partition price. -/
namespace Ternary.NemesiaProject
open Cycle Lift
set_option maxHeartbeats 20620000
set_option maxRecDepth 20626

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

theorem odd_lower (h : Proper Q X) (e : Odd Q X) : 2^Q.length≤X.length := by
  induction Q generalizing X with
  | nil =>
    change X.length%2=1 at e
    simp only [List.length_nil,Nat.pow_zero]
    omega
  | cons q Q ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact four_prices h (fun t => ih (tail_good h _) (section_at e t))
      (ih (tail_good h _) (singleton_odd h e))

end Ternary.NemesiaProject
