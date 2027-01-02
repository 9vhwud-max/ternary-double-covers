import Ternary.KolkwitziaSupplyRemove

/-! The tail scale may vary from one to the full dimension. -/
namespace Ternary.KolkwitziaSupply
open Cycle Lift
set_option maxHeartbeats 19640000
set_option maxRecDepth 19646

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank
open KolkwitziaTower
open KolkwitziaReady
open KolkwitziaForce
open KolkwitziaArray

theorem intermediate (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (hn : n≤d) (hs : n*tailCount L r ≤ u*mass L) :
    n*(5*2^d)^(r*q)≤(FreesiaIndex.weight r*d*L.length)^(r*q) * tariff r F u := by
  have e := divide_scale hd (mass_positive h hd) hn hs (uniform v h hd hr)
  have hm : mass L=2^d*L.length := pure_count L
  rw [hm] at e
  exact remove e

end Ternary.KolkwitziaSupply
