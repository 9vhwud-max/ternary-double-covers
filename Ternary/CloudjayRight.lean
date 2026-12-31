import Ternary.CloudjayLeft

/-! Retain an exponential reward for the occurrences meeting the omitted point. -/
namespace Ternary.Cloudjay
open Cycle Lift
set_option maxHeartbeats 7220000
set_option maxRecDepth 7226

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

def singles : {n : Nat} → Box n → Nat
  | 0,_ => 0
  | _+1,b => (if Snowjay.bit b.1 then 1 else 0)+singles b.2

def reward (e : Colors d) (b : Box d) :=
  2^singles b * hit b (Snowjay.input e)

theorem side_bonus (s : Side) (a : Hue) :
    2^(if Snowjay.bit s then 1 else 0)*s.hit a ≤ price a s true := by
  cases s <;> rename_i u <;> revert a u <;> decide

theorem bonus (e : Colors d) (b : Box d) :
    reward e b ≤ ticket e b (endBit d true) := by
  unfold reward
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    change 2^((if Snowjay.bit s then 1 else 0)+singles b)*
      (s.hit (e 0)*hit b (Snowjay.input (cut e))) ≤ price (e 0) s true*ticket (cut e) b (endBit d true)
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (side_bonus s (e 0)) (ih (cut e) b)

def reserve (L : List (Box d)) (e : Colors d) := (L.map (reward e)).sum

theorem reserve_bounds (L : List (Box d)) (e : Colors d) :
    tally L (Snowjay.input e)≤reserve L e ∧ reserve L e≤pool L e (endBit d true) := by
  induction L with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b L ih =>
    have p : hit b (Snowjay.input e)≤reward e b := by
      unfold reward
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact ⟨Nat.add_le_add p ih.1,Nat.add_le_add (bonus e b) ih.2⟩

end Ternary.Cloudjay
