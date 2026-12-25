import Ternary.GrebeBound

/-! A fourfold support cannot saturate one pivot and spend three at another. -/
namespace Ternary.Stilt
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Sora Myrtle
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {f : Plan d}

theorem ballot_le (L : List (Box d)) (f : Plan d) (i j k : Fin d) :
    bids L f i j k ≤ 3 := by
  have := bit L f i j k 0
  have := bit L f i j k 1
  have := bit L f i j k 2
  unfold bids sum3; omega

theorem tip_bill (R : Route L f) (i j k : Fin d) :
    3 * bids L f i j k ≤ 2 * Sora.count L i j k := by
  have vow (v : Z) : 3 * mark L f i j k v ≤ tip L i j k v := by
    by_cases x : 0 < mark L f i j k v
    · have := (R.bid x).price; have := bit L f i j k v; omega
    omega
  have := vow 0; have := vow 1; have := vow 2
  have s := tip_sum L i j k
  unfold sum3 at s
  unfold bids sum3
  omega

/-- If a four-box support is paid in full at one pivot,
the next pivot cannot even have one two-way ballot. -/
theorem four_hinge (R : Route L f) (H : Base L) (q : Sora.count L i j k = 4)
    (a : liftCost L f i j k = 4) : liftCost L f j i k ≤ 2 := by
  have one (v : Z) : mark L f j i k v + mark L f j k i v ≤ 1 := by
    have p := R.rate H j i k v
    have z := tip_cap L j i k v
    rw [c12 L j i] at z
    have ai := bit L f j i k v
    have ak := bit L f j k i v
    apply Nat.le_of_not_lt
    intro no
    have h := R.bid (show 0 < mark L f j i k v by omega)
    have m := (R.bid (show 0 < mark L f j k i v by omega)).source
    obtain ⟨w,_,odd⟩ := h.signal m
    have := R.full H (a.trans q.symm) w
    have := H.row_parts h.distinct v w
    have c := both_caps L j i k v w
    have := row_part_cap L j i k v w
    rw [c12 L j i] at c
    omega
  have pay (v : Z) : 3 * (mark L f j i k v + mark L f j k i v) ≤ tip L j i k v := by
    have := one v
    by_cases p : 0 < mark L f j i k v
    · have := (R.bid p).price; omega
    by_cases q : 0 < mark L f j k i v
    · have b := (R.bid q).price; rw [tip_rev] at b; omega
    omega
  have := pay 0; have := pay 1; have := pay 2
  have s := tip_sum L j i k
  rw [c12 L j i,q] at s
  unfold sum3 at s
  unfold liftCost bids sum3; omega

theorem short (R : Route L f) (H : Base L)
    (q : Sora.count L i j k ≤ 5) :
    liftCost L f i j k ≤ 4 ∧ (Sora.count L i j k = 5 ∨ liftCost L f i j k ≤ 3 ∨
      (Sora.count L i j k = 4 ∧ liftCost L f j i k ≤ 2)) := by
  have g := R.ceiling H i j k
  by_cases e : liftCost L f i j k = Sora.count L i j k
  · have := R.full_values H e
    have := four_hinge R H (i:=i) (j:=j) (k:=k)
    grind
  omega

end Ternary.Stilt
