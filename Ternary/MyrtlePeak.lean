import Ternary.MyrtleRoute

/-! The same four triple occurrences cannot saturate two different cuts. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {f : Plan d}

theorem c12 (L : List (Box d)) (i j k : Fin d) :
    Sora.count L i j k = Sora.count L j i k := by unfold Sora.count; rw [cube12]

theorem c23 (L : List (Box d)) (i j k : Fin d) :
    Sora.count L i j k = Sora.count L i k j := by unfold Sora.count; rw [cube23]

theorem both_caps (L : List (Box d)) (i j k : Fin d) (v w : Z) :
    face L (cube i j k) i j v w ≤ tip L j i k w ∧
    tip L i j k v + tip L j i k w ≤
      Sora.count L i j k + face L (cube i j k) i j v w := by
  unfold tip freqAt face Sora.count
  rw [cube12 j i,← total_plus,← total_plus]
  constructor <;> apply total_le <;> intro b _
  all_goals rcases hit_bit b i v with e|e <;> rcases hit_bit b j w with z|z <;> simp [e,z]

theorem Route.full_values (R : Route L f) (H : Base L)
    (e : liftCost L f i j k = Sora.count L i j k) :
    Sora.count L i j k = 0 ∨ Sora.count L i j k = 4 ∨ Sora.count L i j k = 6 := by
  have t := tip_sum L i j k
  unfold sum3 at t
  have := R.full H e 0
  have := R.full H e 1
  have := R.full H e 2
  have := tip_cap L i j k 0
  have := tip_cap L i j k 1
  have := tip_cap L i j k 2
  omega

/-- Two cuts attaining their cost would make every common intersection
either empty or of size four, against the odd signal of a mutual vote. -/
theorem Route.no_four (R : Route L f) (H : Base L) (q : Sora.count L i j k = 4)
    (a : liftCost L f i j k = Sora.count L i j k)
    (b : liftCost L f j i k = Sora.count L j i k) : False := by
  have ex : ∃ v, tip L i j k v ≠ 0 := by
    have e := tip_sum L i j k
    unfold sum3 at e
    apply Classical.byContradiction; intro no
    have z (v) : tip L i j k v = 0 := Classical.byContradiction fun hv => no ⟨v,hv⟩
    simp [z,q] at e
  obtain ⟨v,hv⟩ := ex
  obtain ⟨m,p,r⟩ := (R.full H a v).resolve_left hv
  have u := R.bid (show 0 < mark L f i j k v by omega)
  have z := (R.bid (show 0 < mark L f i k j v by omega)).source
  obtain ⟨w,_,odd⟩ := u.signal z
  have := R.full H b w
  have := H.row_parts u.distinct v w
  have := both_caps L i j k v w
  have := row_part_cap L i j k v w
  omega

theorem Route.two_cuts (R : Route L f) (H : Base L)
    (a : liftCost L f i j k = Sora.count L i j k)
    (b : liftCost L f j i k = Sora.count L j i k) :
    Sora.count L i j k = 0 ∨
      (Sora.count L i j k = 6 ∧ bids L f i j k = 3 ∧
        ∀ v, tip L i j k v = 4 ∧ mark L f i j k v = 1 ∧ mark L f i k j v = 1) := by
  rcases R.full_values H a with h|h|h
  · exact .inl h
  · exact (R.no_four H h a b).elim
  have e := tip_sum L i j k
  unfold sum3 at e
  have p := R.full H a 0
  have q := R.full H a 1
  have r := R.full H a 2
  refine .inr ⟨h,?_,?_⟩
  · unfold bids sum3; omega
  · intro v; rcases three v with rfl|rfl|rfl <;> omega

theorem dead (f : Plan d) (hi : Xi L i ≠ 0) (j k : Fin d) : bids L f i j k = 0 := by
  simp [bids,sum3,mark,hi]

theorem Base.times (H : Base L) (f : Plan d) (ij : i ≠ j) (k : Fin d) :
    3*bids L f i j k + Xi L j ≤ 9 ∨ Xi L i ≠ 0 := by
  by_cases a : Xi L i = 0
  · left
    have b (v : Z) : 3 * mark L f i j k v + Y L i j v ≤ 3 := by
      have p := H.ytype a j v
      by_cases e : Y L i j v = 0
      · have := bit L f i j k v; omega
      simp [mark,e]; omega
    have q := H.columns ij
    unfold sum3 at q
    unfold bids sum3
    have := b 0
    have := b 1
    have := b 2
    omega
  exact .inr a

end Ternary.Myrtle
