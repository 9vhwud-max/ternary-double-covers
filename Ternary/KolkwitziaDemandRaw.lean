import Ternary.KolkwitziaDemandTerms

/-! Retain the shortfall in the binary three-row estimate. -/
namespace Ternary.KolkwitziaDemand
open Cycle Lift
set_option maxHeartbeats 19650000
set_option maxRecDepth 19656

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

set_option exponentiation.threshold 5000 in
theorem raw (h : Double L) (hd : 0<d) :
    d*mass L*gap d (mass L) (tailCount L 3)^4830 ≤
    (24*d*mass L)^4830*(fixedCost*(4718629*mass L+4096*(d*tailCount L 3))) := by
  have a := residual KolkwitziaExponent.shared_rule h hd (by decide)
  rw [entries.2.2,KolkwitziaExponent.gain.1,terms] at a
  exact a

end Ternary.KolkwitziaDemand
