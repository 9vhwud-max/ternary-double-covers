import Ternary.NemesiaCopyEmbedding

/-! No label is listed twice. -/
namespace Ternary.NemesiaCopy
open Cycle Lift
set_option maxHeartbeats 20810000
set_option maxRecDepth 20816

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

theorem distinct (n : Nat) : (keys n).Nodup := by
  induction n with
  | zero => change ([()] : List Unit).Nodup; simp
  | succ n ih =>
    rw [keys,List.nodup_append]
    refine ⟨prefix_free _ _ ih,prefix_free _ _ ih,?_⟩
    intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    cases e

end Ternary.NemesiaCopy
