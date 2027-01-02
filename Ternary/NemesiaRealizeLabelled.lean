import Ternary.NemesiaMatchModel

/-! Define an affine table representation without conditions on the unused labels. -/
namespace Ternary.NemesiaRealize
open Cycle Lift
set_option maxHeartbeats 20780000
set_option maxRecDepth 20786

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch

def Labels (X : List α) (D : Move α) (L : List (Box d)) :=
  ∃ Y, Y.Sublist X ∧ ∃ Q B, Aff X D Q ∧ Matches Y Q B ∧ (Y.map B).Perm L

theorem floor {L : List (Box d)} (h : Double L) (v : Space X D) (f : Labels X D L) :
    2*2^d≤X.length := by
  obtain ⟨Y,s,Q,B,e,a,g⟩ := f
  have z := NemesiaSpan.floor_size (model h v s e a g)
  rwa [NemesiaLabel.width a] at z

end Ternary.NemesiaRealize
