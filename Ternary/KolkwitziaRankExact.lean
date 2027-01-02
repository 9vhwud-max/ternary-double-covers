import Ternary.KolkwitziaRankDivide

/-! Cancel the common exponential from the two sides. -/
namespace Ternary.KolkwitziaRank
open Cycle Lift
set_option maxHeartbeats 19590000
set_option maxRecDepth 19596

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube

theorem sparse (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (hs : d*tailCount L r ≤ u*mass L) :
    d*(5*2^d)^(r*q)≤(FreesiaIndex.weight r*d*L.length)^(r*q) * tariff r F u := by
  have e := divide (mass_positive h hd) hs (uniform v h hd hr)
  have hm : mass L=2^d*L.length := pure_count L
  rw [hm] at e
  exact FreesiaExact.rescale e

end Ternary.KolkwitziaRank
