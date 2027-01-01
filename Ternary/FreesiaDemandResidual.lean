import Ternary.FreesiaTrimPower

/-! An unconditional inequality for the amount left after cutting off the tail. -/
namespace Ternary.FreesiaDemand
open Cycle Lift
set_option maxHeartbeats 17460000
set_option maxRecDepth 17466

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
def exponent (r : Nat) := r * rank r 2

theorem exponent_pos (hr : 0<r) : 0<exponent r :=
  Nat.mul_pos hr (rank_pos _ _)

theorem residual (h : Double L) (hd : 0<d) (hr : 0<r) :
    d*mass L*gap d (mass L) (tailCount L r)^exponent r ≤
    (4*(2^r-2)*d*mass L)^exponent r *
      (FreesiaRank.factor r 2 * budgetAt (2*r) d (mass L) (tailCount L r)) :=
  pay_power (mass_positive h hd) (FreesiaSlice.transfer h hr) (trim h hd r)

end Ternary.FreesiaDemand
