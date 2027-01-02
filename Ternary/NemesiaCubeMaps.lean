import Ternary.NemesiaBinaryTranslation

/-! Translate labels of one fixed first bit. -/
namespace Ternary.NemesiaCube
open Cycle Lift
set_option maxHeartbeats 20800000
set_option maxRecDepth 20806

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

theorem block (a b : Key (n+1))
    (h : ((keys n).map (move n a.2 b.2)).Perm (keys n)) (t : Bool) :
    (((keys n).map (putBit t)).map (move (n+1) a b)).Perm
      ((keys n).map (putBit (a.1 ^^ b.1 ^^ t))) := by
  rw [List.map_map,head_step,←List.map_map]
  exact h.map _

end Ternary.NemesiaCube
