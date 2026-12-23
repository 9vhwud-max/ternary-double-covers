import Ternary.PeakReserve

/-! Integer propagation of the strict and non-strict mixed floors.
Only the small table on (singleton count, smallest omitted class)
uses reduction; all face counts are treated symbolically. -/
namespace Ternary.Peak
open Lower Chart OpalBase
set_option maxHeartbeats 2600000

private theorem tariff (f b : Nat) (lo : 3 ≤ f) (hi : 3*b+f ≤ 17) :
    (f ≤ 14 → cardRate f < 16*(f+2)) ∧
    (3*b+f ≤ 15 → 16*(f+3) ≤ cardRate f + 16*b → f=3) ∧
    cardRate f + 16*b < 16*(f+4) :=
  (by decide +kernel : ∀ i : Fin 18, ∀ j : Fin 6, 3 ≤ i.val → 3*j.val+i.val ≤ 17 →
    (i.val ≤ 14 → cardRate i.val < 16*(i.val+2)) ∧
    (3*j.val+i.val ≤ 15 → 16*(i.val+3) ≤ cardRate i.val+16*j.val → i.val=3) ∧
    cardRate i.val+16*j.val < 16*(i.val+4))
    ⟨f,by omega⟩ ⟨b,by omega⟩ lo hi

private theorem first (m : Fin 3 → Nat) (n : Nat)
    (pos : 0 < sum3 m) (small : ∀ j, m j ≤ 15) :
    2 ≤ fees 15 m ∧ (0 < n → (∀ j, 2*n≤m j) → 3 ≤ fees 15 m) := by
  have := small 0;have := small 1;have := small 2
  unfold sum3 at pos
  simp only [fees,extraFace,sum3,levy]
  constructor
  · split <;> split <;> split <;> split <;> omega
  intro g p
  have := p 0;have := p 1;have := p 2
  simp only [ite_eq_left (show 0<m 0 ∧ m 0≤15 by omega),
    ite_eq_left (show 0<m 1 ∧ m 1≤15 by omega),ite_eq_left (show 0<m 2 ∧ m 2≤15 by omega)]
  omega

private theorem second (m : Fin 3 → Nat) (sz : 0 < sum3 m ∧ sum3 m ≤ 31) :
    1 ≤ fees 15 m ∧ ((∀ j, 0 < m j) → 2 ≤ fees 15 m) := by
  unfold sum3 at sz
  simp only [fees,extraFace,sum3,levy]
  constructor
  · split <;> split <;> split <;> split <;> omega
  intro h
  have := h 0;have := h 1;have := h 2
  split <;> split <;> split <;> omega

private theorem eighteen (m : Fin 3 → Nat) (sz : sum3 m=18)
    (sm : ∀ j, m j ≤ 17 ∧ m j≠1 ∧ m j≠2) : 2 ≤ fees 15 m := by
  have := sm 0;have := sm 1;have := sm 2
  unfold sum3 at sz
  simp only [fees,extraFace,sum3,levy]
  split <;> split <;> split <;> omega

theorem sieve (s f b g : Nat) (m : Fin 3 → Nat)
    (size : (s ≤ 15 ∧ g=0) ∨ (16 ≤ s ∧ s ≤ 17 ∧ g=1))
    (lo : 3 ≤ f) (u : 3*b+f ≤ s)
    (a : f+sum3 m=2*s) (y : ∀ j, 2*b ≤ m j)
    (z : ∀ j, m j ≤ s ∧ m j ≠ 1 ∧ (g=1 → m j≠2))
    (three : f=3 → 3*(f+2*g+fees 15 m) ≤ s)
    (pay : 16*(f+2*g+fees 15 m) ≤ cardRate f + 16*b) :
    f=s ∧ 15 ≤ s ∧ (39+s)*s < 48*(f+2*g+fees 15 m) := by
  have ⟨w,p,q⟩ := tariff f b lo (by omega)
  rcases size with ⟨hi,rfl⟩|⟨l,h,rfl⟩
  · obtain ⟨e,t⟩ := first m b (by omega) (fun j => Nat.le_trans (z j).1 hi)
    have : b=0 := by
      apply Classical.byContradiction;intro nz
      have := t (by omega) y
      have k := p (by omega) (by omega)
      have := three k
      omega
    have fs : f=15 ∧ s=15 := by omega
    rw [fs.2];omega
  obtain ⟨e,t⟩ := second m (by omega)
  have az : b=0 := by
    apply Classical.byContradiction;intro nz
    have := t (fun j => by have := y j;omega)
    omega
  have lf : 16 ≤ f := by
    have : cardRate 15=282 := rfl
    omega
  by_cases eq : f=s
  · rcases (show s=16 ∨ s=17 by omega) with rfl|rfl <;> omega
  have extra := eighteen m (by omega) (fun j => ⟨by have := z j;omega,(z j).2.1,(z j).2.2 rfl⟩)
  have k : f=16 := by omega
  rw [k,show cardRate 16=306 by rfl] at pay
  omega

end Ternary.Peak
