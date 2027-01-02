import Ternary.KolkwitziaTowerEmpty

/-! Every rule gives a dimension-independent power under a mark cap. -/
namespace Ternary.KolkwitziaTower
open Cycle Lift
set_option maxHeartbeats 19600000
set_option maxRecDepth 19606

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank

theorem capped (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (cap : ∀ y, countAt L y < 2^r) :
    d*(5*2^d)^(r*q) ≤ (FreesiaIndex.weight r*d*L.length)^(r*q) * tariff r F 0 :=
  sparse v h hd hr (by simp [empty_tail cap])

end Ternary.KolkwitziaTower
