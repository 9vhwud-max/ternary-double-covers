import Ternary.FreesiaDemandResidual

/-! The number of windows never exceeds the dimension times total mass. -/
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
theorem cover_mass (h : Double L) (hd : 0<d) : 4^d≤d*mass L := by
  have a (c : Window d) : degree L c ≤ d*countAt L c := by
    by_cases t : degree L c=0
    · simp [t]
    have p := supported h c (Nat.pos_of_ne_zero t)
    exact Nat.le_trans (degree_cap L c) (Nat.le_mul_of_pos_right d (by omega))
  have e := census_mono 1 1 a
  rw [census_mul] at e
  have g : Brant.tally (degree L) ≤ d*mass L := e
  have u := requests_total h
  have f := Nat.le_mul_of_pos_left (mass L) hd
  omega

end Ternary.FreesiaDemand
