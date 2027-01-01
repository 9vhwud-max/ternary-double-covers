import Ternary.AsphodelArrayCube

/-! Count every active incidence instead of just requests. -/
namespace Ternary.AsphodelPattern
open Cycle Lift
set_option maxHeartbeats 16850000
set_option maxRecDepth 16856

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
open AsphodelGuard
open AsphodelMatrix
open AsphodelInterlock
variable {M X P Q W t : Nat}
open AsphodelArray
theorem all_receipts (L : List (Box d)) (v : Window d) :
    Brant.degree L v≤active L v := by
  apply sumI_mono
  intro i
  have t := tick_le L v i
  by_cases e : tick L v i=1
  · rw [e,tick_live e];omega
  omega

theorem budget (h : Double L) :
    6*4^d≤3*mass L+2*Brant.tally (active L) := by
  have t := requests_total h
  have b : Brant.tally (Brant.degree L)≤Brant.tally (active L) :=
    census_mono 1 1 (all_receipts L)
  omega

end Ternary.AsphodelPattern
