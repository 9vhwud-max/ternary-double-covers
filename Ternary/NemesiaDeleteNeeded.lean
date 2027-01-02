import Ternary.NemesiaResidueExhaust

/-! A positive exact cover hits every trit. -/
namespace Ternary.NemesiaDelete
open Cycle Lift
set_option maxHeartbeats 20490000
set_option maxRecDepth 20496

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

theorem yes_at (hk : 0<k) (h : Grid k (q::Q) Y) (t : Fin 3) :
    ∃ z ∈ Y, q t z=true :=
  List.length_filter_pos_iff.mp (positive hk (section_at h t))

end Ternary.NemesiaDelete
