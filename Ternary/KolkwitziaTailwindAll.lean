import Ternary.KolkwitziaDemandRaw

/-! Keep the full upper tail of the mark multiplicity. -/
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
theorem all_covers (h : Double L) (hd : 0<d) :
    d*mass L*(5*4^d)^4830 ≤
    (24*d*mass L)^4830*(fixedCost*(4718629*mass L+4096*(d*tailCount L 3))) := by
  have a := uniform KolkwitziaExponent.shared_rule h hd (by decide)
  rw [FreesiaGain.weights.2,KolkwitziaExponent.gain.1,terms] at a
  exact a

end Ternary.KolkwitziaTailwind
