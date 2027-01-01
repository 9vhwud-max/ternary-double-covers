import Ternary.FreesiaIndexSmall

/-! A fixed power independent of dimension for every mark threshold. -/
namespace Ternary.FreesiaLimit
open Cycle Lift
set_option maxHeartbeats 17490000
set_option maxRecDepth 17496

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
/-- Unconditional, with no a priori cap on the number of marks. -/
theorem uniform (h : Double L) (hd : 0<d) (hr : 0<r) :
    d*mass L*(5*4^d)^exponent r ≤
    (FreesiaIndex.weight r*d*mass L)^exponent r *
      (FreesiaRank.factor r 2 * budgetAt (2*r) d (mass L) (tailCount L r)) := by
  rcases Nat.le_total (3*mass L+2*d*tailCount L r) (4^d) with t|t
  · exact short_tail h hd hr t
  exact ample_tail (cover_mass h hd) (Nat.le_trans t (reserve hr _ _ _))
    (exponent_pos hr) (Nat.le_max_left _ _)

end Ternary.FreesiaLimit
