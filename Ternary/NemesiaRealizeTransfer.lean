import Ternary.NemesiaRealizeLabelled

/-! Obtain a lower bound on the number of available labels and equality cases for box counts. -/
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

theorem sizes {L : List (Box d)} (h : Double L) (v : Space X D)
    (f : Labels X D L) (b : X.length≤2*2^d) :
    L.length=2*2^d ∨ 2*L.length=3*2^d := by
  obtain ⟨Y,s,Q,B,e,a,g⟩ := f
  rw [←NemesiaLabel.width a] at b
  have z := (NemesiaExit.dichotomy (model h v s e a g) b).2
  have t := g.length_eq
  rw [List.length_map] at t
  rwa [NemesiaLabel.width a,t] at z

end Ternary.NemesiaRealize
