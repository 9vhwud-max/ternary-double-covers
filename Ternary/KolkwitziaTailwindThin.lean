import Ternary.KolkwitziaTailwindAll

/-! Interpolate the improvement using the observed sparsity of that tail. -/
namespace Ternary.KolkwitziaTailwind
open Cycle Lift
set_option maxHeartbeats 19660000
set_option maxRecDepth 19666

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
open KolkwitziaSupply
open KolkwitziaDemand

set_option exponentiation.threshold 5000 in
theorem thin (h : Double L) (hd : 0<d) (hn : n≤d)
    (hs : n*tailCount L 3 ≤ u*mass L) :
    n*(5*2^d)^4830 ≤
    (24*d*L.length)^4830 * (fixedCost*(4718629+4096*u)) := by
  have a := intermediate KolkwitziaExponent.shared_rule h hd (by decide) hn hs
  rw [FreesiaGain.weights.2,KolkwitziaExponent.gain.1,
    KolkwitziaRank.tariff,entries.1,entries.2.1] at a
  exact a

end Ternary.KolkwitziaTailwind
