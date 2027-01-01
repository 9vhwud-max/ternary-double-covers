import Ternary.FreesiaSliceShortfall

/-! A simultaneous switch transports the moment to conflict tickets. -/
namespace Ternary.FreesiaSlice
open Cycle Lift
set_option maxHeartbeats 17440000
set_option maxRecDepth 17446

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
open FreesiaSpread
open FreesiaGate
theorem transfer (h : Double L) (hr : 0<r) :
    mass L * gap d (mass L) (tailCount L r) ^ r ≤
    (4*(2^r-2)*mass L)^r*Brant.tally (tickets L r) := by
  have e := moment (sites d) (spreadAt L) (countAt L) (fun _ a => spread_support a) hr
  exact low_power (gap_le h hr) e (transported L hr)

end Ternary.FreesiaSlice
