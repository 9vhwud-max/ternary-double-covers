import Ternary.FreesiaEnvelopeMass

/-! A lower bound on the number, not just the weight, of high windows. -/
namespace Ternary.FreesiaEnvelope
open Cycle Lift
set_option maxHeartbeats 17530000
set_option maxRecDepth 17536

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
open FreesiaIndex
open FreesiaLimit
open FreesiaExact
open FreesiaGain
open FreesiaTailCost
/-- At inverse-linear cost, every fixed multiplicity tail must be macroscopic. -/
theorem forced {a : Nat} (h : Double L) (hd : 0<d) (hr : 0<r)
    (length : d*L.length ≤ a*2^d)
    (large : 2*tariff r a*Dotterel.fee (2*r) ≤ 5^exponent r*d) :
    5^exponent r*(2^d*L.length) ≤ 2*tariff r a*4^(2*r)*tailCount L r := by
  have hm : mass L=2^d*L.length := pure_count L
  rw [←hm]
  exact isolate hd (at_scale h hd hr length) large

end Ternary.FreesiaEnvelope
