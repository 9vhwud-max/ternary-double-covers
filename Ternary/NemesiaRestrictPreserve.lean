import Ternary.NemesiaRestrictEither

/-! Equality of two affine readings is itself an affine test. -/
namespace Ternary.NemesiaRestrict
open Cycle Lift
set_option maxHeartbeats 20550000
set_option maxRecDepth 20556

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

theorem negate (h : Bit X D f) : Bit X D (fun z => !f z) := by
  intro a ha b hb z hz
  simp only [h a ha b hb z hz]
  exact (show ∀ x y t : Bool, (!(x ^^ y ^^ t)) = ((!x) ^^ (!y) ^^ (!t)) from by decide) _ _ _

theorem agrees (h : Bit X D f) (e : Bit X D g) :
    Bit X D (fun z => !(f z ^^ g z)) := negate (mixed h e)

end Ternary.NemesiaRestrict
