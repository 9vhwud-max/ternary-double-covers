import Ternary.NemesiaPairHistogram

/-! Price a proper family by counting its actual pair sides. -/
namespace Ternary.NemesiaPair
open Cycle Lift
set_option maxHeartbeats 20600000
set_option maxRecDepth 20606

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

theorem counted (h : Proper (q::Q) X) :
    incidences q X=X.length+bin q X 2 ∧
    incidences q X+bin q X 1=2*X.length := by
  induction X with
  | nil => simp [incidences,bin]
  | cons a X ih =>
    have v := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [add_state,bin_cons,List.length_cons]
    rcases h a List.mem_cons_self q List.mem_cons_self with e | e <;> simp [e] <;> omega

end Ternary.NemesiaPair
