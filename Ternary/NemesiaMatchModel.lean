import Ternary.NemesiaMatchPermute

/-! Pass from the original double-cover problem to a model on parameters. -/
namespace Ternary.NemesiaMatch
open Cycle Lift
set_option maxHeartbeats 20770000
set_option maxRecDepth 20776

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint

theorem model {L : List (Box d)} {B : α → Box d} (h : Double L)
    (v : Space X D) (s : Y.Sublist X) (e : Aff X D Q) (f : Matches Y Q B)
    (g : (Y.map B).Perm L) : Model 2 X Y D Q :=
  ⟨by decide,s,reflect f (double_perm g h),proper f,v,e⟩

end Ternary.NemesiaMatch
