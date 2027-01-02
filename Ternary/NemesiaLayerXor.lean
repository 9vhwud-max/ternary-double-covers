import Ternary.NemesiaLayerLayer

/-! Differences of two affine tests are affine tests. -/
namespace Ternary.NemesiaLayer
open Cycle Lift
set_option maxHeartbeats 20520000
set_option maxRecDepth 20526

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

theorem mixed (h : Bit X D f) (e : Bit X D g) :
    Bit X D (fun z => f z ^^ g z) := by
  intro a ha b hb z hz
  simp only [h a ha b hb z hz,e a ha b hb z hz]
  exact (show ∀ a b c u v w : Bool, ((a ^^ b ^^ c) ^^ (u ^^ v ^^ w)) =
    ((a ^^ u) ^^ (b ^^ v) ^^ (c ^^ w)) from by decide) _ _ _ _ _ _

end Ternary.NemesiaLayer
