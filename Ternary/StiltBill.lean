import Ternary.StiltVertex

/-! Global prices and a small-residue obstruction. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

theorem parts (L : List (Box d)) : 6*blocks L big+blocks L residue=C L 3 := by
  have e : (fun i j k => 6 * table L big i j k + table L residue i j k) =
      size3 L := by funext i j k; exact fit _
  have t := congrArg sumT e
  rw [addT,mulT,flat L big rfl,flat L residue rfl,size_total] at t
  omega

theorem totals (R : Route L f) (H : Base L) :
    5*demand L ≤ 12*C L 3 + 18*blocks L big ∧
    (5*demand L = 12*C L 3 + 18*blocks L big →
      blocks L residue = 5*blocks L small ∧
      ∀ i, fan (liftCost L f) i = 6*fan (table L big) i + 4*fan (table L small) i) := by
  let F : Array3 d := fun i j k => 5*Six (bids L f) i j k
  let G : Array3 d := fun i j k => 12*size3 L i j k+18*table L big i j k
  have a : sumT F = 5*(6*demand L) := by
    unfold F; rw [mulT,six_total,(H.aggregate f).1]
  have b : sumT G = 12*(6*C L 3)+18*(6*blocks L big) := by
    unfold G; rw [addT,mulT,mulT,flat L big rfl,size_total]
  have p (i j k) : F i j k ≤ G i j k := (price R H i j k).1
  have := monoT p
  refine ⟨by omega,fun t => ?_⟩
  have q := exactT p (by omega)
  have r (i j k) := (price R H i j k).2 (q i j k)
  constructor
  · have u : table L residue = fun i j k => 5*table L small i j k := by
      funext i j k; exact (r i j k).1
    have y := congrArg sumT u
    rw [flat L residue rfl,mulT,flat L small rfl] at y; omega
  intro i
  have u : liftCost L f i = fun j k => 6*table L big i j k+4*table L small i j k := by
    funext j k; exact (r i j k).2
  unfold fan; rw [u]; simp only [sumI_add,sumI_mul]

theorem few (R : Route L f) (H : Base L) (z : ∀ j, Xi L j=0 ∨ Xi L j=9)
    (m : blocks L residue ≤ 4) : demand L ≤ 18*blocks L big := by
  have step (i j) : sumI (bids L f i j) ≤ 3*sumI (table L big i j) := by
    have t := ward H z f i j
    by_cases y : sumI (table L big i j) = 0
    · have e (k) : 3*bids L f i j k ≤ 2*table L residue i j k := by
        have r : big (size3 L i j k) = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_trans (sumI_ge (table L big i j) k) (Nat.le_of_eq y))
        unfold table residue
        rw [r,Nat.mul_zero,Nat.sub_zero]
        by_cases h : Distinct i j k
        · rw [show size3 L i j k = Sora.count L i j k from ite_eq_left h]
          exact tip_bill R i j k
        rw [R.diag h]; omega
      have u := sumI_mono e
      rw [sumI_mul,sumI_mul] at u
      have := pair_mass L residue rfl i j
      omega
    omega
  have q := sumI_mono (fun i => sumI_mono (step i))
  simp only [sumI_mul] at q
  change sumT (bids L f) ≤ 3 * sumT (table L big) at q
  rw [(H.aggregate f).1,flat L big rfl] at q
  omega

end Ternary.Stilt
