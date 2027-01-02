import Ternary.NemesiaDimensionMinimum

/-! At the minimum parameter dimension there are exactly two size options. -/
namespace Ternary.NemesiaDimension
open Cycle Lift
set_option maxHeartbeats 20830000
set_option maxRecDepth 20836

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
open NemesiaCopies

theorem rigid {L : List (Box d)} (h : Double L) (e : Coded n L) (b : n≤d+1) :
    n=d+1 ∧ (L.length=2*2^d ∨ 2*L.length=3*2^d) := by
  have t := Nat.le_antisymm b (minimum_bits h e)
  refine ⟨t,sizes h (space n) e ?_⟩
  rw [NemesiaBinary.size,t,Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_refl _

end Ternary.NemesiaDimension
