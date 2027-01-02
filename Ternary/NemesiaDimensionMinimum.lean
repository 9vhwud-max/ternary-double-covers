import Ternary.NemesiaCopiesInjective

/-! Even a very short list requires at least one more bit than the dimension. -/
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

theorem minimum_bits {L : List (Box d)} (h : Double L) (e : Coded n L) :
    d+1≤n := by
  have v := NemesiaRealize.floor h (space n) e
  rw [NemesiaBinary.size,Nat.mul_comm 2,←Nat.pow_succ] at v
  exact Nat.le_of_not_gt (fun z => Nat.not_lt_of_ge v (Nat.pow_lt_pow_right (by decide) z))

end Ternary.NemesiaDimension
