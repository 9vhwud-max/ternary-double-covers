import Ternary.NemesiaProjectBound

/-! Every used pair side supplies two of the three trit slices. -/
namespace Ternary.NemesiaSplit
open Cycle Lift
set_option maxHeartbeats 20630000
set_option maxRecDepth 20636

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

def Pairs (q : Col α) (X : List α) := ∀ z ∈ X, arity q z=2

theorem pair_count (h : Pairs q X) : incidences q X=2*X.length := by
  induction X with
  | nil => simp [incidences]
  | cons z X ih =>
    rw [add_state,h z List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons]
    omega

end Ternary.NemesiaSplit
