import Ternary.NemesiaCopiesAll

/-! A sublist of parameters still names each occurrence separately. -/
namespace Ternary.NemesiaCopies
open Cycle Lift
set_option maxHeartbeats 20820000
set_option maxRecDepth 20826

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch
open NemesiaRealize
open NemesiaBinary
open NemesiaCube
open NemesiaCopy

def Coded (n : Nat) (L : List (Box d)) := Labels (keys n) (move n) L

theorem labels {L : List (Box d)} (h : Coded n L) :
    ∃ Y : List (Key n), Y.Nodup ∧ Y.length=L.length := by
  obtain ⟨Y,s,Q,B,_,_,v⟩ := h
  have p := v.length_eq
  rw [List.length_map] at p
  exact ⟨Y,List.Nodup.sublist s (distinct _),p⟩

end Ternary.NemesiaCopies
