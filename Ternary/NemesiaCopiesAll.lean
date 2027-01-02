import Ternary.NemesiaCopyDistinct

/-! Every binary word is available as a parameter. -/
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

theorem full (w : Key n) : w∈keys n := by
  induction n with
  | zero => cases w; exact List.mem_cons_self
  | succ n ih =>
    rcases w with ⟨b,v⟩
    change putBit b v ∈ keys (n+1)
    rw [keys,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨v,ih v,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨v,ih v,rfl⟩)

end Ternary.NemesiaCopies
