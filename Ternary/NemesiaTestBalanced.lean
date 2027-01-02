import Ternary.NemesiaTestSplit

/-! A varying affine test takes each value on half of the parameters. -/
namespace Ternary.NemesiaTest
open Cycle Lift
set_option maxHeartbeats 20540000
set_option maxRecDepth 20546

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

theorem balanced (v : Space X D) (h : Bit X D f) (e : Varies X f) :
    2*(X.filter f).length=X.length := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := e
  have w : (X.filter f).length=(X.filter (fun z => !f z)).length :=
    measure v ha hb (fun z hz => by simp [h a ha b hb z hz,ea,eb])
  have c := split_count X f
  omega

end Ternary.NemesiaTest
