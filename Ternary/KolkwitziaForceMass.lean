import Ternary.KolkwitziaReadyBase

/-! If the dimension pays the fixed term, many high windows remain. -/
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

theorem forced_mass {a : Nat} (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r)
    (length : d*L.length ≤ a*2^d)
    (large : 2*invoice r q F a*Dotterel.fee (2*r) ≤ 5^(r*q)*d) :
    5^(r*q)*mass L ≤ 2*invoice r q F a*4^(2*r)*tailCount L r :=
  FreesiaTailCost.isolate hd (KolkwitziaReady.base v h hd hr length) large

end Ternary.KolkwitziaForce
