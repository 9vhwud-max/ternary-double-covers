import Ternary.KolkwitziaTailwindThin

/-! The power gain at a tail of order one over the dimension. -/
namespace Ternary.KolkwitziaIndex
open Cycle Lift
set_option maxHeartbeats 19670000
set_option maxRecDepth 19676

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

set_option exponentiation.threshold 5000 in
theorem high_eight (h : Double L) (hd : 0<d) (hs : d*tailCount L 3 ≤ u*mass L) :
    d*(5*2^d)^4830 ≤
    (24*d*L.length)^4830 * (fixedCost*(4718629+4096*u)) :=
  thin h hd (Nat.le_refl d) hs

end Ternary.KolkwitziaIndex
