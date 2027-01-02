import Ternary.KolkwitziaFixedAmount

/-! An explicit positive fraction of total mass in the count of windows with eight marks or more. -/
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

set_option exponentiation.threshold 5000 in
theorem demanded {a : Nat} (h : Double L) (hd : 0<d)
    (length : d*L.length ≤ a*2^d)
    (large : 2*priceAt a*4718629 ≤ 5^4830*d) :
    5^4830*(2^d*L.length) ≤ 2*priceAt a*4096*tailCount L 3 := by
  have hm : mass L=2^d*L.length := pure_count L
  rw [←hm]
  exact FreesiaTailCost.isolate hd (scale_bound h hd length) large

end Ternary.KolkwitziaFixed
