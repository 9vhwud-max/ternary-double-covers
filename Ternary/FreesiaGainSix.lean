import Ternary.FreesiaGainValues

/-! A finite power inequality under a six-mark cap. -/
namespace Ternary.FreesiaGain
open Cycle Lift
set_option maxHeartbeats 17510000
set_option maxRecDepth 17516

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
theorem high_eight {u : Nat} (h : Double L) (hd : 0<d)
    (hs : d*tailCount L 3 ≤ u*mass L) :
    d*(5*2^d)^1752346656870 ≤
      (24*d*L.length)^1752346656870 * multiplier 3 u := by
  have e := FreesiaExact.sparse h hd (by decide : 0<3) hs
  rw [powers.2,weights.2] at e
  exact e

theorem six (h : Double L) (hd : 0<d) (cap : ∀ v, countAt L v≤6) :
    d*(5*2^d)^1752346656870 ≤
      (24*d*L.length)^1752346656870 * multiplier 3 0 := by
  have e := FreesiaExact.capped h hd (by decide : 0<3) (fun v =>
    Nat.lt_of_le_of_lt (cap v) (by decide))
  rw [powers.2,weights.2] at e
  exact e

end Ternary.FreesiaGain
