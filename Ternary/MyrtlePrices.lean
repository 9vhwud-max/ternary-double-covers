import Ternary.MyrtlePeak

/-! One local integer premium for the six orders of each triple. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

variable {f : Plan d}

def premium (L : List (Box d)) (f : Plan d) (i j k : Fin d) :=
  if Xi L j = 0 then 0 else bids L f i j k

def bundles (L : List (Box d)) (f : Plan d) (i j k : Fin d) :=
  (Six (premium L f) i j k + 3) / 4

def Thick (L : List (Box d)) := ∀ j, Xi L j = 0 ∨ 6 ≤ Xi L j

def Priced (L : List (Box d)) (f : Plan d) (i j k : Fin d) :=
  Six (bids L f) i j k + 5 * bundles L f i j k ≤ 3 * size3 L i j k ∧
  (Thick L → Six (bids L f) i j k + 2 * Six (premium L f) i j k ≤ 3 * size3 L i j k)

theorem price12 (L : List (Box d)) (f : Plan d) (i j k : Fin d) :
    Priced L f i j k ↔ Priced L f j i k := by
  unfold Priced bundles
  rw [six12 (bids L f) i j,six12 (premium L f) i j,size12 L i j]

theorem price23 (L : List (Box d)) (f : Plan d) (i j k : Fin d) :
    Priced L f i j k ↔ Priced L f i k j := by
  unfold Priced bundles
  rw [six23 (bids L f) i j,six23 (premium L f) i j,size23 L i j]

theorem three_fees (L : List (Box d)) (f : Plan d) (i j k : Fin d) :
    Six (bids L f) i j k =
      liftCost L f i j k + liftCost L f j i k + liftCost L f k i j := by
  unfold Six liftCost; omega

theorem Route.clean (R : Route L f) (H : Base L) (h : Distinct i j k)
    (a : Xi L i = 0) (b : Xi L j = 0) (c : Xi L k = 0) : Priced L f i j k := by
  have z : Six (premium L f) i j k = 0 := by simp [Six,premium,a,b,c]
  have x := (R.ceiling H i j k).1
  have y := (R.ceiling H j i k).1
  have w := (R.ceiling H k i j).1
  rw [← c12 L i j k] at y
  rw [c12 L k i j,c23 L i k j] at w
  unfold Priced bundles
  rw [three_fees,z,show size3 L i j k = Sora.count L i j k from ite_eq_left h]
  omega

theorem Route.one (R : Route L f) (H : Base L) (h : Distinct i j k)
    (a : Xi L i = 0) (b : Xi L j = 0) (c : Xi L k ≠ 0) : Priced L f i j k := by
  have z : Six (premium L f) i j k = bids L f i k j + bids L f j k i := by
    simp [Six,premium,a,b,c]
  have u : liftCost L f k i j = 0 := by simp [liftCost,dead f c]
  have x := R.ceiling H i j k
  have y := R.ceiling H j i k
  have t := R.two_cuts H (i:=i) (j:=j) (k:=k)
  rw [← c12 L i j k] at y t
  have r := (H.times f h.2.1 j).resolve_right (fun e => e a)
  have s := (H.times f h.2.2 i).resolve_right (fun e => e b)
  have g : bids L f i k j + bids L f j k i ≤ liftCost L f i j k + liftCost L f j i k := by
    unfold liftCost; omega
  unfold Priced bundles
  rw [three_fees,z,u,show size3 L i j k = Sora.count L i j k from ite_eq_left h]
  constructor
  · by_cases pos : 0 < bids L f i k j + bids L f j k i
    · have v : (bids L f i k j + bids L f j k i + 3)/4 = 1 := by omega
      rw [v]
      by_cases small : Sora.count L i j k ≤ 4
      · omega
      omega
    omega
  · intro dense; have := dense k; omega

theorem Route.two (R : Route L f) (H : Base L) (h : Distinct i j k)
    (b : Xi L j ≠ 0) (c : Xi L k ≠ 0) : Priced L f i j k := by
  have z : Six (premium L f) i j k = liftCost L f i j k := by
    simp [Six,premium,b,c,dead f c,dead f b,liftCost]
  have u : liftCost L f k i j = 0 := by simp [liftCost,dead f c]
  have v : liftCost L f j i k = 0 := by simp [liftCost,dead f b]
  have x := R.ceiling H i j k
  unfold Priced bundles
  rw [three_fees,z,u,v,show size3 L i j k = Sora.count L i j k from ite_eq_left h]
  have cap : liftCost L f i j k ≤ 6 := by
    have := bit L f i j k 0
    have := bit L f i k j 0
    have := bit L f i j k 1
    have := bit L f i k j 1
    have := bit L f i j k 2
    have := bit L f i k j 2
    unfold liftCost bids sum3; omega
  by_cases e : liftCost L f i j k ≤ 4 <;> omega

theorem Route.diag (R : Route L f) (h : ¬Distinct i j k) : bids L f i j k = 0 := by
  by_cases z : 0 < bids L f i j k
  · obtain ⟨v,t⟩ := R.some z
    exact (h t.distinct).elim
  omega

theorem Route.price (R : Route L f) (H : Base L) (i j k : Fin d) : Priced L f i j k := by
  by_cases p : Distinct i j k
  · have q := p
    unfold Distinct at q
    by_cases a : Xi L i = 0
    · by_cases b : Xi L j = 0
      · by_cases c : Xi L k = 0
        · exact R.clean H p a b c
        exact R.one H p a b c
      by_cases c : Xi L k = 0
      · rw [price23]; exact R.one H (by unfold Distinct; grind) a c b
      exact R.two H p b c
    rw [price12,price23]
    by_cases b : Xi L j = 0
    · by_cases c : Xi L k = 0
      · exact R.one H (by unfold Distinct; grind) b c a
      exact R.two H (by unfold Distinct; grind) c a
    rw [price12]
    exact R.two H (by unfold Distinct; grind) b a
  have w : bids L f i j k = 0 := R.diag p
  unfold Distinct at p
  have a := R.diag (i:=j) (j:=i) (k:=k) (by unfold Distinct; grind)
  have b := R.diag (i:=i) (j:=k) (k:=j) (by unfold Distinct; grind)
  have c := R.diag (i:=k) (j:=i) (k:=j) (by unfold Distinct; grind)
  have e := R.diag (i:=k) (j:=j) (k:=i) (by unfold Distinct; grind)
  have r := R.diag (i:=j) (j:=k) (k:=i) (by unfold Distinct; grind)
  simp [Priced,bundles,Six,premium,a,b,c,e,r,w]

end Ternary.Myrtle
