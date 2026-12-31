import Ternary.MossjayExcess

/-! The smaller singleton count at the omitted point gives an exponential surplus. -/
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

theorem reserve_floor (L : List (Box d)) (e : Colors d) (r : Nat)
    (q : ∀ b∈L, hit b (Snowjay.input e)=1 → r≤singles b) :
    2^r*tally L (Snowjay.input e)≤reserve L e := by
  induction L with
  | nil => simp [tally,reserve]
  | cons b L ih =>
    have p : 2^r*hit b (Snowjay.input e)≤reward e b := by
      unfold reward
      rcases Snowjay.binary b (Snowjay.input e) with u|u
      · rw [u,Nat.mul_zero,Nat.mul_zero]
        exact Nat.le_refl _
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (q _ (by simp) u))
    change 2^r*(hit b (Snowjay.input e)+tally L (Snowjay.input e)) ≤ reward e b+reserve L e
    rw [Nat.mul_add]
    exact Nat.add_le_add p (ih (fun a m => q a (List.mem_cons_of_mem _ m)))

theorem scaled {L : List (Box d)} {e : Colors d} (r : Nat)
    (h : Double L) (p : Isolated L e)
    (q : ∀ b∈L, hit b (Snowjay.input e)=1 → r≤singles b) :
    2^d+2^r≤L.length := by
  have s := reserve_floor L e r q
  have t := retained (k:=2) h p
  rw [h] at s
  omega

end Ternary.Mossjay
