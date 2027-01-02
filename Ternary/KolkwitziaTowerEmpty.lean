import Ternary.KolkwitziaRankExact

/-! A multiplicity cap annihilates the tail without an averaging loss. -/
namespace Ternary.KolkwitziaTower
open Cycle Lift
set_option maxHeartbeats 19600000
set_option maxRecDepth 19606

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount
open KolkwitziaGrowth
open KolkwitziaCube
open KolkwitziaRank

theorem empty_tail (cap : ∀ v, countAt L v < 2^r) : tailCount L r=0 := by
  have e (v : Window d) : high L r v=0 := no (Nat.not_le_of_lt (cap v))
  simp only [tailCount,Brant.tally,funext e,census_const,Nat.zero_mul]

end Ternary.KolkwitziaTower
