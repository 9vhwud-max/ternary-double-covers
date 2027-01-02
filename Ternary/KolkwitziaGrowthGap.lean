import Ternary.KolkwitziaGrowthSupport

/-! Transfer a rule to an unconditional power estimate on the residual. -/
namespace Ternary.KolkwitziaGrowth
open Cycle Lift
set_option maxHeartbeats 19570000
set_option maxRecDepth 19576

open Lower Chart Plover Heron Brant Cormorant Dotterel
open FreesiaPaint FreesiaBinary FreesiaSame FreesiaWitness FreesiaSlice
open KolkwitziaBlend
variable {d n r q F u M H : Nat} {L : List (Box d)}
open KolkwitziaAmount

theorem residual (v : Rule r q F) (h : Double L) (hd : 0<d) (hr : 0<r) :
    d*mass L*gap d (mass L) (tailCount L r)^(r*q) ≤
    (4*(2^r-2)*d*mass L)^(r*q) *
      (F * budgetAt (2*r) d (mass L) (tailCount L r)) :=
  FreesiaTrim.pay_power (mass_positive h hd) (FreesiaSlice.transfer h hr)
    (supported_power v h hd)

end Ternary.KolkwitziaGrowth
