import Ternary.NemesiaChangeSpace

/-! Individual affine tests commute with each translation. -/
namespace Ternary.NemesiaChange
open Cycle Lift
set_option maxHeartbeats 20510000
set_option maxRecDepth 20516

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

theorem perm_aff {D : Move α} (h : Aff X D Q) (e : Q.Perm R) : Aff X D R :=
  fun q hq => h q (e.mem_iff.mpr hq)

theorem reduce_bit {D : Move α} (h : Bit X D f) (e : Y ⊆ X) : Bit Y D f :=
  fun a ha b hb z hz => h a (e ha) b (e hb) z (e hz)

end Ternary.NemesiaChange
