import Ternary.NemesiaStageData

/-! A proper used grid forces exact halving of each ambient trit slice. -/
namespace Ternary.NemesiaStage
open Cycle Lift
set_option maxHeartbeats 20570000
set_option maxRecDepth 20576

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
open NemesiaHalves

theorem halve (h : Model k X Y D (q::Q)) (t : Fin 3) :
    2*(X.filter (q t)).length=X.length :=
  balanced h.space (is_bit h.aff t) (changes h.pos h.sub h.grid h.good t)

theorem cut_model (h : Model k X Y D (q::Q)) (t : Fin 3) :
    Model k (X.filter (q t)) (Y.filter (q t)) D Q :=
  ⟨h.pos,h.sub.filter _,section_at h.grid t,tail_good h.good _,
    fibre h.space (is_bit h.aff t),NemesiaLayer.drop h.aff _⟩

end Ternary.NemesiaStage
