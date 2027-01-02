import Ternary.KolkwitziaSupplyIntermediate

/-! The constants for six sampled coordinates. -/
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

def fixedCost := KolkwitziaProportion.expense 2 161 5

theorem entries : Dotterel.fee (2*3)=4718629 ∧ 4^(2*3)=4096 ∧ 4*(2^3-2)=24 := by
  decide

theorem terms (d M H : Nat) :
    budgetAt (2*3) d M H=4718629*M+4096*(d*H) := by
  rw [budgetAt,entries.1,entries.2.1]

end Ternary.KolkwitziaDemand
