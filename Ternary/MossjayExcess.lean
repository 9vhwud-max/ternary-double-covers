import Ternary.CloudjayRight

/-! Exact excess and a strict lower bound with arbitrarily many tag words. -/
namespace Ternary.Mossjay
open Cycle Lift
set_option maxHeartbeats 7230000
set_option maxRecDepth 7236

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay
open Cloudjay

/-- Exact excess in terms of the opposite corner, not just a strict inequality. -/
theorem excess {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k) (p : Isolated L e) :
    2*L.length=k*2^d+pool L e (endBit d true) := by
  rw [exact_balance h p,start_value e h]

theorem retained {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k) (p : Isolated L e) :
    k*2^d+reserve L e≤2*L.length := by
  rw [excess h p]
  exact Nat.add_le_add_left (reserve_bounds L e).2 _

theorem lower {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k) (p : Isolated L e) :
    k*(2^d+1)≤2*L.length := by
  have a := (reserve_bounds L e).1
  rw [h] at a
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.le_trans (Nat.add_le_add_left a _) (retained h p)

theorem strict {L : List (Box d)} {e : Colors d}
    (h : Double L) (p : Isolated L e) : 2^d<L.length := by
  have a := lower (k:=2) h p
  omega

theorem defect {L : List (Box d)} (h : Double L) (m : L.length≤2^d)
    (e : Colors d) : ∃ i j, i≠j ∧ ¬∃ Q, Tests L e i j Q := by
  apply Classical.byContradiction
  intro t
  have p : Isolated L e := by
    intro i j n
    exact Classical.byContradiction fun q => t ⟨i,j,n,q⟩
  exact (Nat.not_lt_of_ge m) (strict h p)

end Ternary.Mossjay
