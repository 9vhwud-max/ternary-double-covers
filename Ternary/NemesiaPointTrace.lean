import Ternary.NemesiaWordTrit

/-! Project a double cover through any trit slice. -/
namespace Ternary.NemesiaPoint
open Cycle Lift
set_option maxHeartbeats 20760000
set_option maxRecDepth 20766

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord

theorem tail {B : α → Box (d+1)} (h : Matches Y (q::Q) B)
    (e : Double (Y.map B)) (t : Fin 3) :
    Double ((Y.filter (q t)).map (fun z => (B z).2)) := by
  intro x
  rw [Matches] at h
  exact (fixed h.1 t x).symm.trans (e _)

end Ternary.NemesiaPoint
