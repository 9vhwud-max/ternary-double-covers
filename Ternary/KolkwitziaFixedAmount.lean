import Ternary.KolkwitziaIndexSix

/-! The length scale constrains the actual tail budget. -/
namespace Ternary.KolkwitziaFixed
open Cycle Lift
set_option maxHeartbeats 19680000
set_option maxRecDepth 19686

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
open KolkwitziaTailwind
open KolkwitziaIndex

def priceAt (a : Nat) := (24*a)^4830*fixedCost

set_option exponentiation.threshold 5000 in
theorem scale_bound {a : Nat} (h : Double L) (hd : 0<d)
    (length : d*L.length ≤ a*2^d) :
    5^4830*d*mass L ≤ priceAt a*(4718629*mass L+4096*(d*tailCount L 3)) := by
  have e := KolkwitziaReady.base KolkwitziaExponent.shared_rule h hd (by decide) length
  rw [KolkwitziaReady.invoice,FreesiaGain.weights.2,KolkwitziaExponent.gain.1,terms] at e
  exact e

end Ternary.KolkwitziaFixed
