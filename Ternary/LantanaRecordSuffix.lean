import Ternary.LantanaRecordCut

/-! Restrict every label at all possible leading letters. -/
namespace Ternary.LantanaRecord
open Cycle Lift
set_option maxHeartbeats 19730000
set_option maxRecDepth 19736

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack

def descend (f : γ → InkAt α β) : γ × α → InkAt α β :=
  fun p => restrictLabel (f p.1) p.2

theorem descend_colour {C : List β} {f : γ → InkAt α β}
    (v : ∀ i, Coloured C (f i)) (p : γ × α) : Coloured C (descend f p) :=
  fun _ _ => v p.1 _ _

end Ternary.LantanaRecord
