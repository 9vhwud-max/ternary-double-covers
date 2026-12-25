import Ternary.StiltHinge

/-! Support fees with the two possible nonzero equality types. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

def big (u : Nat) : Nat := if 6 ≤ u then 1 else 0
def small (u : Nat) : Nat := if u = 5 then 1 else 0
def residue (u : Nat) : Nat := u - 6*big u

theorem fit (u : Nat) : 6*big u + residue u = u := by
  unfold residue big; split <;> omega

theorem local_vote (R : Route L f) (H : Base L) (i j k : Fin d) :
    let q := size3 L i j k
    liftCost L f i j k ≤ 6 ∧
    (q=0 → liftCost L f i j k = 0) ∧
    (0<q → q<5 → liftCost L f i j k < q ∨
      (q=4 ∧ liftCost L f i j k = 4 ∧ liftCost L f j i k ≤ 2)) ∧
    (q=5 → liftCost L f i j k ≤ 4) := by
  by_cases h : Distinct i j k
  · have u : size3 L i j k = Sora.count L i j k := ite_eq_left h
    have w : liftCost L f i j k ≤ 6 := Nat.add_le_add (ballot_le L f i j k) (ballot_le L f i k j)
    have t := R.ceiling H i j k
    have x := short R H (i:=i) (j:=j) (k:=k)
    dsimp
    refine ⟨w,by omega,fun a b => ?_,fun z => (x (by omega)).1⟩
    by_cases e : liftCost L f i j k = Sora.count L i j k
    · have := R.full_values H e
      have := four_hinge R H (i:=i) (j:=j) (k:=k) (by omega) (by omega)
      omega
    omega
  have hj : ¬Distinct i k j := by unfold Distinct at *; grind
  have z : size3 L i j k = 0 := ite_eq_right h
  simp [liftCost,R.diag h,R.diag hj,z]

theorem price (R : Route L f) (H : Base L) (i j k : Fin d) :
    let u := size3 L i j k
    let p := Six (bids L f) i j k
    5*p ≤ 12*u+18*big u ∧
    (5*p = 12*u+18*big u →
      residue u = 5*small u ∧ liftCost L f i j k = 6*big u+4*small u) := by
  have a := local_vote R H i j k
  have b := local_vote R H j k i
  have c := local_vote R H k i j
  dsimp only at a b c ⊢
  rw [size23 L j k,size12 L j i] at b
  rw [size12 L k i,size23 L i k] at c
  have r : liftCost L f i k j = liftCost L f i j k := Nat.add_comm _ _
  have s : liftCost L f j k i = liftCost L f j i k := Nat.add_comm _ _
  have t : liftCost L f k j i = liftCost L f k i j := Nat.add_comm _ _
  rw [s,t] at b
  rw [three_fees]
  unfold residue small big
  split <;> split <;> omega

end Ternary.Stilt
