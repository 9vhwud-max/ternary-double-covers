import Ternary.KolkwitziaForceMass

/-! Express this demand in terms of the number of boxes. -/
namespace Ternary.KolkwitziaForce
open Cycle Lift
set_option maxHeartbeats 19620000
set_option maxRecDepth 19626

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

theorem forced {a : Nat} (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (length : d*L.length ≤ a*2^d)
    (large : 2*invoice r q F a*Dotterel.fee (2*r) ≤ 5^(r*q)*d) :
    5^(r*q)*(2^d*L.length) ≤ 2*invoice r q F a*4^(2*r)*tailCount L r := by
  have hm : mass L=2^d*L.length := pure_count L
  rw [←hm]
  exact forced_mass v h hd hr length large

end Ternary.KolkwitziaForce
