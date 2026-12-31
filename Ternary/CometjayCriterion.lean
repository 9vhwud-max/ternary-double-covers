import Ternary.CometjayFromIdentity

/-! Combining local matrices and whole-list cancellations. -/
namespace Ternary.Cometjay
open Cycle Lift
set_option maxHeartbeats 7450000
set_option maxRecDepth 7456

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay
open Reedfin
open Dawnjay (Local Edge sidePair)
open Icejay (quiet_case high_sum low_sum)
open Limejay (total_level total_high total_quiet)
open Thistlejay (order together scale_out)

theorem sum_bound {A : Book d} {L : List (Box d)} (hk : 1≤k) (c : ∀ x, tally L x=k)
    (v : ∀ r, charge L Query.hi A r+charge L Query.lo A r=2*k*level A r) :
    2^d+(k-1)≤L.length := by
  have t := order (fun r => level A r+(k-1)*quiet A r) (charge L Query.hi A)
    (fun r => at_query hk c (v r))
  rw [together,total_level,scale_out,total_quiet,total_high,Nat.mul_comm (k-1),←Nat.mul_add] at t
  exact Nat.le_of_mul_le_mul_left t (Firejay.positive A)

theorem joint {L : List (Box d)} (a : Alternative L) (hk : 1≤k)
    (c : ∀ x, tally L x=k) : 2^d+(k-1)≤L.length :=
  sum_bound hk c (Mosslark.identity a c)

theorem strict {L : List (Box d)} (h : Double L) (a : Alternative L) :
    2^d<L.length := joint a (by decide : 1≤2) h

theorem obstruction {L : List (Box d)} (h : Double L) (m : L.length≤2^d) :
    ∃ i j, i<j ∧ ¬MatrixAt (fun b => b∈L) i j ∧ ¬Vanishes L i j := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_lt_of_ge m
  apply strict h
  intro i j n
  by_cases p : MatrixAt (fun b => b∈L) i j
  · exact Or.inl p
  exact Or.inr (Classical.byContradiction fun v => z ⟨i,j,n,p,v⟩)

end Ternary.Cometjay
