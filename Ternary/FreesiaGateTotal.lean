import Ternary.FreesiaGateClamp

/-! A threshold-dependent lower bound on total diameter. -/
namespace Ternary.FreesiaGate
open Cycle Lift
set_option maxHeartbeats 17430000
set_option maxRecDepth 17436

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaCut
open FreesiaJoint
open FreesiaSpread
/-- A single payment per high window, even with many marks there. -/
theorem total_clamp (h : Double L) (hr : 0<r) :
    6*4^d≤3*mass L+(2^r-2)*Brant.tally (spreadAt L)+2*d*tailCount L r := by
  have a := requests_total h
  have b := census_mono 1 1 (clamp h hr)
  rw [census_mul,census_add,census_mul,census_mul] at b
  unfold tailCount
  rw [Nat.add_assoc]
  exact Nat.le_trans a (Nat.add_le_add_left b _)

end Ternary.FreesiaGate
