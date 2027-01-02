import Ternary.KolkwitziaIndexRelative

/-! In particular it applies under a cap of six marks per window. -/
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

theorem six (h : Double L) (hd : 0<d) (cap : ∀ y, countAt L y ≤ 6) :
    d*(5*2^d)^4830 ≤ (24*d*L.length)^4830 * (fixedCost*4718629) := by
  have z : tailCount L 3=0 := empty_tail (fun y =>
    Nat.lt_of_le_of_lt (cap y) (by decide : 6<2^3))
  have a := high_eight (u:=0) h hd (by simp [z])
  rw [Nat.mul_zero,Nat.add_zero] at a
  exact a

end Ternary.KolkwitziaIndex
