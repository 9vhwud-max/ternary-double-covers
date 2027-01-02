import Ternary.NemesiaLayerXor

/-! Transfer an arbitrary Boolean selector along a translation. -/
namespace Ternary.NemesiaShift
open Cycle Lift
set_option maxHeartbeats 20530000
set_option maxRecDepth 20536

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

theorem measure (v : Space X D) {a b : α} (ha : a∈X) (hb : b∈X)
    (e : ∀ z ∈ X, f (D a b z)=g z) :
    (X.filter f).length=(X.filter g).length := by
  have w := ((v a ha b hb).filter f).length_eq
  rw [List.filter_map,List.length_map,
    List.filter_congr (show ∀ z ∈ X, (f ∘ D a b) z=g z from e)] at w
  exact w.symm

end Ternary.NemesiaShift
