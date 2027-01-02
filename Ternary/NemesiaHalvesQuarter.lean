import Ternary.NemesiaRestrictPreserve

/-! Two compatible affine observations retain a quarter. -/
namespace Ternary.NemesiaHalves
open Cycle Lift
set_option maxHeartbeats 20560000
set_option maxRecDepth 20566

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}
open NemesiaLayer
open NemesiaShift
open NemesiaTest
open NemesiaRestrict

theorem quarter (v : Space X D) (h : Bit X D f) (w : Bit X D g)
    (hz : z∈X) (a : f z=true) (b : g z=true) :
    X.length ≤ 4*(X.filter (fun y => f y && g y)).length := by
  have s := at_least v h hz a
  have t := at_least (fibre v h) (within w f) (List.mem_filter.mpr ⟨hz,a⟩) b
  rw [List.filter_filter,List.filter_congr (show ∀ y ∈ X,
    (g y && f y)=(f y && g y) from fun _ _ => Bool.and_comm _ _)] at t
  omega

end Ternary.NemesiaHalves
