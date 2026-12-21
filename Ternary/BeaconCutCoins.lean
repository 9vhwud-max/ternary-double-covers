import Ternary.BeaconCutInvert

/-! The volume of a box in a full window is a power of two. -/
namespace Ternary.BeaconCut
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode AuroraDense
open scoped Classical
variable {n d : Nat}


def top : (d : Nat) → Window d
  | 0 => ()
  | d+1 => (none,top d)

def coins : Nat → Nat → Nat
  | 0, v => v
  | d+1, v => v%2 + coins d (v/2)

theorem increment (d k r : Nat) (e : k ≤ d) :
    coins d (2^k+r) ≤ coins d r + 1 := by
  induction d generalizing k r with
  | zero => rw [show k = 0 by omega];simp [coins,Nat.add_comm]
  | succ d ih =>
    rw [coins,coins]
    cases k with
    | zero =>
      rcases (show (1+r)/2 = r/2 ∨ (1+r)/2 = 1+r/2 by omega) with p|p
      · rw [Nat.pow_zero,p];omega
      · have b := ih 0 (r/2) (by omega)
        rw [Nat.pow_zero] at b ⊢
        rw [p];omega
    | succ k =>
      rw [Nat.pow_succ,show (2^k*2+r)/2=2^k+r/2 by omega]
      have := ih k (r/2) (by omega)
      omega

theorem top_vol (b : Box d) : vol (top d) b = 2 ^ pairs b := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have o : ∀ v, overlap none (.one v) = 1 := by decide
    have t : ∀ v, overlap none (.omitOne v) = 2 := by decide
    simp only [top,vol,pairs]
    cases e : b.1 <;> simp [o,t,ih,Nat.pow_succ,Nat.mul_comm]

theorem coins_le (L : List (Box d)) :
    coins d (profile L (top d)) ≤ L.length := by
  induction L with
  | nil =>
    have b (t : Nat) : coins t 0 = 0 := by
      induction t with
      | zero => rfl
      | succ k ih => simp [coins,ih]
    exact Nat.le_of_eq (b d)
  | cons b l ih =>
    rw [profile,total_cons,top_vol,List.length_cons]
    exact Nat.le_trans (increment _ _ _ (pairs_le b)) (Nat.succ_le_succ ih)

def chargeLeaf (F : Window d → Nat) := max (tariff F) (coins d (F (top d)))

theorem leaf_bound (L : List (Box d)) : chargeLeaf (profile L) ≤ L.length :=
  Nat.max_le.mpr ⟨profile_tariff L,coins_le L⟩

end Ternary.BeaconCut
