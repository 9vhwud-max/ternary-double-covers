import Ternary.MyrtleChoice

/-! Choosing and counting votes without identifying differently ordered occurrences. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

abbrev Plan (d : Nat) := Fin d → Fin d → Z → Fin d

def Route (L : List (Box d)) (f : Plan d) : Prop :=
  ∀ i j v, Xi L i = 0 → i ≠ j → Y L i j v = 0 → Bid L i j (f i j v) v

variable {f : Plan d}

theorem Base.choose (H : Base L) : ∃ f, Route L f := by
  have p (i j : Fin d) (v : Z) : ∃ k,
      Xi L i = 0 → i ≠ j → Y L i j v = 0 → Bid L i j k v := by
    by_cases e : Xi L i = 0 ∧ i ≠ j ∧ Y L i j v = 0
    · obtain ⟨k,hk⟩ := H.find_bid e.1 e.2.1 v e.2.2
      exact ⟨k,fun _ _ _ => hk⟩
    exact ⟨i,fun a b c => (e ⟨a,b,c⟩).elim⟩
  exact ⟨fun i j v => Classical.choose (p i j v),fun i j v => Classical.choose_spec (p i j v)⟩

def mark (L : List (Box d)) (f : Plan d) (i j k : Fin d) (v : Z) : Nat :=
  if Xi L i = 0 ∧ i ≠ j ∧ Y L i j v = 0 then (if k = f i j v then 1 else 0) else 0

def bids (L : List (Box d)) (f : Plan d) (i j k : Fin d) := sum3 (mark L f i j k)

def liftCost (L : List (Box d)) (f : Plan d) (i j k : Fin d) :=
  bids L f i j k + bids L f i k j

theorem bit (L : List (Box d)) (f : Plan d) (i j k : Fin d) (v : Z) :
    mark L f i j k v ≤ 1 := by unfold mark; grind

theorem Route.bid (R : Route L f) (e : 0 < mark L f i j k v) : Bid L i j k v := by
  unfold mark at e
  split at e
  · next a =>
    split at e
    · next z => rw [z]; exact R i j v a.1 a.2.1 a.2.2
    contradiction
  contradiction

theorem Route.some (R : Route L f) (e : 0 < bids L f i j k) : ∃ v, Bid L i j k v := by
  unfold bids sum3 at e
  by_cases a : 0 < mark L f i j k 0
  · exact ⟨0,R.bid a⟩
  by_cases b : 0 < mark L f i j k 1
  · exact ⟨1,R.bid b⟩
  exact ⟨2,R.bid (by omega)⟩

theorem Route.rate (R : Route L f) (H : Base L) (i j k : Fin d) (v : Z) :
    2*(mark L f i j k v + mark L f i k j v) ≤ tip L i j k v ∧
    (2*(mark L f i j k v + mark L f i k j v) = tip L i j k v →
       tip L i j k v = 0 ∨ (tip L i j k v = 4 ∧ mark L f i j k v = 1 ∧ mark L f i k j v = 1)) ∧
    (tip L i j k v ≤ 3 → mark L f i j k v + mark L f i k j v ≤ 1) := by
  have := bit L f i j k v
  have := bit L f i k j v
  have a : 0 < mark L f i j k v → 3 ≤ tip L i j k v := fun u => (R.bid u).price
  have b : 0 < mark L f i k j v → 3 ≤ tip L i j k v := by
    intro u; rw [tip_rev]; exact (R.bid u).price
  have c : 0 < mark L f i j k v → 0 < mark L f i k j v → 4 ≤ tip L i j k v :=
    fun u t => reciprocal H (R.bid u) (R.bid t)
  omega

theorem Route.ceiling (R : Route L f) (H : Base L) (i j k : Fin d) :
    liftCost L f i j k ≤ Sora.count L i j k ∧
    (Sora.count L i j k < 3 → liftCost L f i j k = 0) ∧
    (Sora.count L i j k = 3 → liftCost L f i j k ≤ 2) := by
  have e := tip_sum L i j k
  unfold liftCost bids sum3 at *
  have p (u : Z) :
      (0 < mark L f i j k u + mark L f i k j u → 3 ≤ tip L i j k u) ∧
      (tip L i j k u ≤ Sora.count L i j k) := by
    refine ⟨?_,tip_cap _ _ _ _ _⟩; intro a
    by_cases b : 0 < mark L f i j k u
    · exact (R.bid b).price
    rw [tip_rev]
    exact (R.bid (show 0 < mark L f i k j u by omega)).price
  have := p 0
  have := p 1
  have := p 2
  have := R.rate H i j k 0
  have := R.rate H i j k 1
  have := R.rate H i j k 2
  constructor
  · omega
  constructor
  · intro t; omega
  · intro t; omega

theorem Route.full (R : Route L f) (H : Base L) (e : liftCost L f i j k = Sora.count L i j k)
    (v : Z) :
    tip L i j k v = 0 ∨
    (tip L i j k v = 4 ∧ mark L f i j k v = 1 ∧ mark L f i k j v = 1) := by
  apply (R.rate H i j k v).2.1
  have a := tip_sum L i j k
  have := (R.rate H i j k 0).1
  have := (R.rate H i j k 1).1
  have := (R.rate H i j k 2).1
  unfold liftCost bids sum3 at e
  unfold sum3 at a
  rcases three v with rfl|rfl|rfl <;> omega

end Ternary.Myrtle
