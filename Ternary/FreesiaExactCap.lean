import Ternary.FreesiaExactScale

/-! The power for a bounded number of marks. -/
namespace Ternary.FreesiaExact
open Cycle Lift
set_option maxHeartbeats 17500000
set_option maxRecDepth 17506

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
theorem capped (h : Double L) (hd : 0<d) (hr : 0<r)
    (cap : ∀ v, countAt L v < 2^r) :
    d*(5*2^d)^exponent r≤(FreesiaIndex.weight r*d*L.length)^exponent r * multiplier r 0 := by
  have z : tailCount L r=0 := by
    have e (v : Window d) : high L r v=0 := no (Nat.not_le_of_lt (cap v))
    simp only [tailCount,Brant.tally,funext e,census_const,Nat.zero_mul]
  exact sparse h hd hr (by simp [z])

end Ternary.FreesiaExact
