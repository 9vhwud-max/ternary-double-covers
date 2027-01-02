import Ternary.LantanaBudgetHeads

/-! Form one table for an arbitrary list of label functions. -/
namespace Ternary.LantanaPack
open Cycle Lift
set_option maxHeartbeats 19720000
set_option maxRecDepth 19726

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget

def stack (I : List γ) (f : γ → InkAt α β) : InkAt α (List β) :=
  fun t b => I.map (fun i => f i t b)

theorem stack_colour {C : List β} {f : γ → InkAt α β}
    (v : ∀ i, Coloured C (f i)) (I : List γ) :
    Coloured (sample I.length C) (stack I f) :=
  fun t b => paint C I (fun i => f i t b) (fun i => v i t b)

end Ternary.LantanaPack
