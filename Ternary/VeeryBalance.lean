import Ternary.VeeryDirection

/-! An arbitrary balanced linear combination of pair estimates. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

theorem sum_rhs {α : Type} (A : List α) (w : α → Nat) (m : Nat) :
    total A (fun i => w i * m) = total A w * m := by
  simp only [Nat.mul_comm _ m,total_scale]

theorem flat {A : List Nat} {m : Nat} {f : Nat → Nat}
    (w : Nat → Nat) (h : ∀ i ∈ A, m ≤ f i) :
    total A w * m ≤ total A (fun i => w i * f i) := by
  rw [← sum_rhs]
  exact total_le _ _ _ fun i hi => Nat.mul_le_mul_left _ (h i hi)

/-- At most one coordinate can have value below the target. Each other
coordinate must then compensate for at least that much. -/
theorem balanced {A : List Nat} (n : A.Nodup) {m : Nat} {w f : Nat → Nat}
    (p : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*m ≤ f i + f j)
    (q : ∀ i ∈ A, 2 * w i ≤ total A w) :
    total A w * m ≤ total A (fun i => w i * f i) := by
  by_cases e : ∃ i ∈ A, f i < m
  · obtain ⟨i,hi,z⟩ := e
    let d := m - f i
    have u : f i + d = m := by unfold d; omega
    have v (j : Nat) (hj : j ∈ A) :
        w j*(m+d) ≤ w j*f j + (if j = i then 2*w i*d else 0) := by
      by_cases k : j = i
      · subst j
        rw [ite_eq_left rfl,← u,Nat.mul_add,Nat.mul_add,Nat.mul_assoc 2]
        omega
      · rw [ite_eq_right k,Nat.add_zero]
        have t := p i hi j hj (Ne.symm k)
        exact Nat.mul_le_mul_left _ (by omega)
    have h := total_le A _ _ v
    rw [sum_rhs,total_plus,isolate n,ite_eq_left hi,Nat.mul_add] at h
    have h' := Nat.mul_le_mul_right d (q i hi)
    omega
  · apply flat w
    intro i hi
    exact Nat.le_of_not_gt (fun x => e ⟨i,hi,x⟩)

def payout (L : List (Item d)) (r : Point d) (b : Box d) (w : Nat → Nat) :=
  total (axes r b) fun i => w i * flow L r b i

theorem floor_pair (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    {w : Nat → Nat} (hw : ∀ i ∈ axes r a.1, 2*w i ≤ total (axes r a.1) w) :
    total (axes r a.1) w * 2^(bridges r a.1) ≤ 4 * payout L r a.1 w := by
  have e := balanced (axes_once r a.1) (m := 2^(bridges r a.1))
    (f := fun i => 4 * flow L r a.1 i) (fun _ hi _ hj => ordinary_pair q ha h hi hj) hw
  simp only [Nat.mul_left_comm _ 4,total_scale] at e
  exact e

theorem floor_mask (q : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (p : units a = 2) (w : Nat → Nat) :
    total (axes r a.1) w * 2^(bridges r a.1) ≤ payout L r a.1 w :=
  flat w (fun _ hi => mask_axis q ha h p hi)

end Ternary.Veery
