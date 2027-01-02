import Ternary.LantanaFamilyPayment

/-! A schedule lists the sampled widths from the first row down to the penultimate row. -/
namespace Ternary.LantanaBound
open Cycle Lift
set_option maxHeartbeats 19810000
set_option maxRecDepth 19816

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t g s c : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLayer KolkwitziaBridge KolkwitziaSubset KolkwitziaSelect
open LantanaPrune
open LantanaRepresentatives
open LantanaBudget
open LantanaPack
open LantanaRecord
open LantanaGrid
open LantanaFaces
open LantanaWalk
open LantanaExchange
open LantanaSplit
open LantanaSeat KolkwitziaPaid
open LantanaFamily

def enough (c : Nat) : List Nat → Nat → Nat → Prop
  | [],g,s => s<g
  | q::u,g,s => 2≤q ∧ enough c u (g*q) (spend c (u.length+1) q g s)

theorem next {u : List Nat} (e : enough c (q::u) g s) :
    2≤q ∧ enough c u (g*q) (spend c (u.length+1) q g s) := e

end Ternary.LantanaBound
