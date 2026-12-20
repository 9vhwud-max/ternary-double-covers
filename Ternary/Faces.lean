import Ternary.SlabMask
import Ternary.ThinMask

/-! A mixed fibre need not be charged at the five-axis loss rate.
Different pieces can drop different coordinates. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {K : Window d → Nat}
  {n : Nat}

def Invoice (L : List (Box d)) (p q : Nat) (K : Window d → Nat) :=
  p * census 1 1 K ≤ q * subtotal K (count L)

theorem invoice_sum {p q} (f : Fin n → Window d → Nat)
    (b : ∀ i, Invoice L p q (f i)) :
    Invoice L p q (fun x => sumI (fun i => f i x)) := by
  unfold Invoice subtotal at *
  have t := sumI_mono b
  rw [sumI_mul,sumI_mul,←census_sumI 1 1 f,
    ←census_sumI 1 1 (fun i x => f i x * count L x)] at t
  simpa only [Nat.mul_comm _ (count L _),sumI_mul] using t

theorem slab_sum (cov : Double L) (five : size A = 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j)
    (f : Fin n → Window d → Nat)
    (legal : ∀ k, ∃ i, ¬ A i ∧ (∀ x, f k x ≤ Y L A x) ∧
      (∀ j, ¬A j → j ≠ i → ∀ x u, f k (put x j u) = f k x) ∧
      (∀ x, f k x ≠ 0 → ∃ u, Y L A (put x i u) = 0)) :
    Invoice L 21 16 (fun x => sumI (fun k => f k x)) := by
  apply invoice_sum; intro k
  obtain ⟨i,a,b,c,e⟩ := legal k
  exact slab_cost cov five sink a b c e

theorem thin_sum (cov : Double L) (five : size A = 5)
    (f : Fin n → Window d → Nat)
    (legal : ∀ k, ∃ i, ¬ A i ∧
      (∀ x, f k x ≠ 0 → count L x = 0 → ∃ j, ¬ A j ∧ j ≠ i ∧ field L j x % 2 = 1) ∧
      (∀ j, ¬ A j → j ≠ i → ∀ x, field L j x % 2 = 1 → ∀ u, f k (put x j u) = f k x)) :
    Invoice L 1 1 (fun x => sumI (fun k => f k x)) := by
  apply invoice_sum; intro k
  obtain ⟨i,a,b,c⟩ := legal k
  simpa only [Invoice,Nat.one_mul] using thin_cost cov five a b c

private theorem whole_mix (L : List (Box d)) (A : Fin d → Prop) :
    census 1 1 (active L A) + census 1 1 (Key L A) + census 1 1 (mixed L A) = 4^d ∧
    subtotal (active L A) (count L) + subtotal (Key L A) (count L) +
      subtotal (mixed L A) (count L) = 2^d * L.length := by
  have v (x) : active L A x + Key L A x + mixed L A x = 1 := by
    rw [Nat.add_assoc, mixed, remaining, Nat.add_sub_of_le (key_sub L A x),outside_odd]
  constructor
  · rw [←census_add,←census_add,funext v,census_const,Nat.one_mul]
  unfold subtotal
  rw [←census_add,←census_add]
  simp only [←Nat.add_mul,v,Nat.one_mul,census_count]

theorem faces (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    {D T R : Window d → Nat}
    (split : ∀ x, D x + T x + R x = mixed L A x)
    (slab : Invoice L 21 16 D) (thin : Invoice L 1 1 T)
    (stable : Outer.Stable L (fun i => ¬A i) R) :
    5280 * 4^d + 1155 * census 1 1 (Key L A) + 1650 * census 1 1 D +
      88 * census 1 1 (Outer.bonus L A) ≤
    5280 * (2^d * L.length) + 480 * census 1 1 R + 88 * census 1 1 (Outer.tax L A) := by
  have cost := whole_cost cov (fun _ => Modular.five) five (key_sub L A) (key_fixed L A)
  have eligible (x) (p : R x ≠ 0) (z : count L x = 0) :
      ∃ i, ¬ A i ∧ field L i x % 2 = 1 := by
    have a := split x
    have b : mixed L A x ≠ 0 := by omega
    have y := (mixed_iff.mp b).1
    obtain ⟨i,_,g⟩ := starred cov z
    exact ⟨i,fun e => Y_eq.mp y ⟨i,e,g⟩,g⟩
  have r := Outer.local_five cov (inside_bound five) R eligible stable
  have e : 60 * census 1 1 (active L A) + census 1 1 (Outer.bonus L A) =
      60 * subtotal (active L A) (count L) + census 1 1 (Outer.tax L A) := by
    simpa only [subtotal,Nat.one_mul] using Outer.balance cov hw (fun _ => 1) (fun _ _ _ _ => rfl)
  obtain ⟨v,m⟩ := whole_mix L A
  rw [←funext split,census_add,census_add] at v
  have a : subtotal D (count L) + subtotal T (count L) + subtotal R (count L) =
      subtotal (mixed L A) (count L) := by
    unfold subtotal
    rw [←census_add,←census_add]
    simp only [←Nat.add_mul,split]
  unfold Invoice at slab thin
  omega
end Ternary.Active.Refine.Cascade
