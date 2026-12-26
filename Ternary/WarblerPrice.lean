import Ternary.WarblerAggregate

/-! A joint criterion using the energy of the normalized prices. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- Either the reciprocal test already works or the second moment of
the reciprocal rates is small enough to use the tilted bound. -/
def FlatEnough (m T W Q : Nat) : Prop :=
  2*m*T ≤ m*W+4*T ∧
  7*(m*m)*Q ≤ 5*((m*W+4*T-2*m*T)*(m*W+4*T-2*m*T))

theorem flat_cover {m T W Q P : Nat} (h : FlatEnough m T W Q)
    (v : 5*((m*W-2*P)*(m*W-2*P)) ≤ 7*(m*m)*Q) :
    T*m ≤ T*2+P := by
  have z := Nat.le_trans v h.2
  have f := h.1
  rw [Nat.mul_assoc 2,Nat.mul_comm m T] at z f
  apply Nat.le_of_not_gt
  intro e
  have a : m*W+4*T-2*(T*m) < m*W-2*P := by omega
  have b := Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self a)
    (show (0:Nat)<5 by decide)
  omega

def Qualified (L : List (Item d)) (r : Point d) (a : Item d) : Prop :=
  Paid L r a ∨
    (units a = 1 ∧ (Aggregate L r a.1 ∨
      FlatEnough (2^(bridges r a.1)) (2^d) (market L r a.1)
        (energy (axes r a.1) (Veery.quote L r a.1))))

theorem tilted_payment (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (p : units a = 1)
    (e : FlatEnough (2^(bridges r a.1)) (2^d) (market L r a.1)
      (energy (axes r a.1) (Veery.quote L r a.1))) :
    2^d*2^(bridges r a.1) ≤ 2^d*2+total L (share r a.1) := by
  have z := weighted_loss (square_bound t ha h p) (Veery.quote L r a.1)
  have y := cash (quote_rates L r a.1)
  exact Nat.le_trans (flat_cover (P:=payout L r a.1 (Veery.quote L r a.1)) e z)
    (Nat.add_le_add_left y _)

end Ternary.Warbler
