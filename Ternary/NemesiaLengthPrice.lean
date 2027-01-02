import Ternary.NemesiaDimensionRigidity

/-! The three-halves lower bound holds in every dimension at the optimal label budget. -/
namespace Ternary.NemesiaLength
open Cycle Lift
set_option maxHeartbeats 20840000
set_option maxRecDepth 20846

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
open NemesiaDimension

theorem price {L : List (Box d)} (h : Double L) (e : Coded n L) (b : n≤d+1) :
    3*2^d≤2*L.length := by
  have t := (rigid h e b).2
  omega

end Ternary.NemesiaLength
