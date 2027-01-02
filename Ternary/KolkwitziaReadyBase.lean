import Ternary.KolkwitziaReadyNormalize

/-! The inverse-linear scale imposes an explicit budget on every rule. -/
namespace Ternary.KolkwitziaReady
open Cycle Lift
set_option maxHeartbeats 19610000
set_option maxRecDepth 19616

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank
open KolkwitziaTower

theorem base {a : Nat} (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (length : d*L.length ≤ a*2^d) :
    5^(r*q)*d*mass L ≤ invoice r q F a * budgetAt (2*r) d (mass L) (tailCount L r) :=
  FreesiaTailCost.ratio (Nat.pow_pos (by decide)) (normalize length) (uniform v h hd hr)

end Ternary.KolkwitziaReady
