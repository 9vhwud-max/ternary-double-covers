import Ternary.NemesiaSplitDouble

/-! Each omission class singly covers every remaining word. -/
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

theorem omission (h : Pairs q X) (g : Grid 2 (q::Q) X) (t : Fin 3) :
    Grid 1 Q (X.filter (fun z => !q t z)) := by
  induction Q generalizing X with
  | nil =>
    have e (i : Fin 3) : (X.filter (q i)).length=2 := section_at g i
    have a := pair_count h
    rw [incidences,e,e,e] at a
    have w := split_count X (q t)
    rw [e] at w
    change (X.filter (fun z => !q t z)).length=1
    omega
  | cons r R ih =>
    rw [Grid,level]
    intro u
    rw [commute]
    have a := section_at (perm_columns (List.Perm.swap r q R) g) u
    exact ih (fun z hz => h z (List.mem_filter.mp hz).1) a

end Ternary.NemesiaSplit
