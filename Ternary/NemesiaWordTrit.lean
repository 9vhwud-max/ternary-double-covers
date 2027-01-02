import Ternary.NemesiaWordGood

/-! The count on a fixed trit is obtained by filtering before projection. -/
namespace Ternary.NemesiaWord
open Cycle Lift
set_option maxHeartbeats 20750000
set_option maxRecDepth 20756

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode

theorem fixed {B : α → Box (d+1)}
    (h : Explains q Y (fun z => (B z).1)) (t : Fin 3) (x : Point d) :
    tally (Y.map B) (t,x) =
    tally ((Y.filter (q t)).map (fun z => (B z).2)) x := by
  induction Y with
  | nil => rfl
  | cons a Y ih =>
    have w := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have v := h a List.mem_cons_self t
    unfold tally at w ⊢
    simp [hit] at w
    cases u : q t a <;> simp [u,hit,v,w]

end Ternary.NemesiaWord
