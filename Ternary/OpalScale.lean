import Ternary.OpalStep

/-! A geometric price can be restarted from any finite table. -/
namespace Ternary.OpalScale
open Lower Chart DawnMix
set_option maxHeartbeats 2900000

def Bound (c t r D : Nat) : Prop :=
  ∀ {L : List (Box D)}, (∀ x, tally L x % 2=0) → c*L.length ≤ t →
    Bill (2^D) t r (c*L.length) (c*NovaCover.weight L)

private theorem pass {d c t r} (low : Bound c t r d) (high : Bound (2*c) (3*t) (r+12) d)
    {L : List (Box d)} (p : ∀ x, tally L x % 2 = 0) (hi : 2*(c*L.length) ≤ 3*t) :
    Budget (2^d) t r (c*L.length) (c*NovaCover.weight L) := by
  refine carry hi (low p) ?_
  have b := high p
  simp only [Nat.mul_assoc 2 c] at b
  exact b hi

theorem extendPrice {c t r : Nat} (a : 36 ≤ r) (prev : ∀ D, Bound c t r D)
    (D : Nat) : Bound (2*c) (3*t) (r+12) D := by
  induction D with
  | zero =>
    intro L p _
    have h := Nat.mul_le_mul_left (2*c) (NovaCover.checker p (fun i => Fin.elim0 i))
    rw [Nat.mul_left_comm _ 2,Nat.pow_zero,Nat.one_mul] at h
    have e := Nat.mul_le_mul_right (2*c*L.length) (show 48 ≤ r+12 by omega)
    unfold Bill NovaSlope.save
    simp only [Nat.pow_zero,Nat.one_mul];omega
  | succ d ih =>
    intro L p hi
    by_cases l : c*L.length ≤ t
    · rw [Nat.mul_assoc 2 c,Nat.mul_assoc 2 c]
      exact nextBill (prev (d+1) p l)
    rw [Nat.mul_assoc 2 c] at hi
    rw [Nat.pow_succ,Nat.mul_assoc 2 c,Nat.mul_assoc 2 c]
    obtain ⟨v,u,b,m⟩ := NovaSlope.minimum L 0
    refine scale _ _ _ _ _ _ _ _ _ _ _ (fun j => NovaCover.weight (restrictList L 0 j))
      (by omega) hi (NovaCover.lengths L 0) u b m (NovaCover.split L 0)
      (NovaCover.charge p 0 v) ?_ ?_
    · apply pass (prev d) ih (LimeFree.evenSingles p 0)
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) hi
    intro j
    apply pass (prev d) ih (LimeProfile.fixed p 0 j)
    have := m j
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))) hi

theorem restart (t r : Nat) (a : 36 ≤ r) (base : ∀ D, Bound 1 t r D)
    (k D : Nat) : Bound (2^k) (t*3^k) (r+12*k) D := by
  induction k generalizing D with
  | zero => rw [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero];exact base D
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_comm (3^k),
      Nat.mul_left_comm t 3,Nat.mul_succ 12,←Nat.add_assoc]
    exact extendPrice (by omega) ih D

end Ternary.OpalScale
