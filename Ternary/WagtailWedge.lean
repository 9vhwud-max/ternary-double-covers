import Ternary.WagtailShare

/-! A two-arm gap, with a discount at adjacent supports of sizes three and four. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

theorem both_blank (a : i ≠ s) (c : k ≠ s) (L : List (Box d)) (j : Fin d) (o : Fin d → Z) :
    cells L s o i j k = sum3 (fun w => sum3 (fun v => row L i k j v w % 2)) := by
  unfold cells col lit; simp [blocked,a,c]

theorem base_cells (H : Hub L s o) (D : Distinct i j k) :
    base s j ≤ cells L s o i j k := by
  by_cases r : j=s
  · subst j
    rw [both_blank D.1 D.2.2.symm,base,ite_eq_left rfl]
    have z := row_mass L D
    rw [H.center] at z
    simp only [sum3] at z ⊢; omega
  simp [base,r]

theorem no_unit (H : Hub L s o) (ij : i ≠ j) (a : i ≠ s) (b : j ≠ s) : Xij L i j ≠ 1 := by
  intro h
  have z (v) : Y L i j v = 0 := by
    have := Y_ne_one H.double H.noPoints i (H.rest i a) j v
    have t := Y_cap L i j ij v
    rw [H.rest j b,h] at t; omega
  have := Y_sum L i j ij
  rw [sum3,z,z,z,h] at this; omega

def discount (p q : Nat) := if p = 3 ∧ q = 4 ∨ p = 4 ∧ q = 3 then 2 else 0

theorem discount_swap (p q : Nat) : discount p q = discount q p := by
  unfold discount; split <;> split <;> omega

def forkPay (p q t : Nat) := rate p + rate q - discount p q + 2*t

theorem fork_swap (p q t : Nat) : forkPay p q t = forkPay q p t := by
  rw [forkPay,forkPay,discount_swap p q,Nat.add_comm (rate p)]

theorem fork_one {p q t : Nat} (a : 3 ≤ p) : 2 ≤ forkPay p q t := by
  unfold forkPay rate discount; split <;> omega

theorem fork_two {p q t : Nat} (a : 3 ≤ p) (c : 3 ≤ q) : 4 ≤ forkPay p q t := by
  unfold forkPay rate discount; split <;> omega

private theorem numeric {p q t x r : Nat} (a : 0 < p) (c : 0 < q) (h : p=1 → q=1 → False)
    (e : 3*x ≤ 3*r+2*p+2*q+4*t) : x ≤ forkPay p q t + r := by
  have b : 2*p+2*q ≤ 3*rate p + 3*rate q + 2 := by
    unfold rate
    by_cases f : p+q ≥ 4
    · omega
    have ne : ¬ (p=1 ∧ q=1) := fun ⟨i,j⟩ => h i j
    rcases (show p=1 ∧ q=2 ∨ p=2 ∧ q=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  unfold forkPay discount; split
  · next i =>
    rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold rate <;> omega
  · omega

theorem wedge (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (c : 0 < Xij L j k) :
    cells L s o i j k ≤ forkPay (Xij L i j) (Xij L j k) (count L i j k) + base s j := by
  have r := all_cost H D q
  by_cases t : Xij L i j = 1 ∧ Xij L j k = 1
  · have f : j=s := by
      by_cases h : j=s
      · exact h
      have x : i=s := by
        by_cases e : i=s
        · exact e
        exact (no_unit H D.1 e h t.1).elim
      exact (no_unit H D.2.2 h (by rw [← x]; exact D.2.1.symm) t.2).elim
    subst j
    have z := row_mass L D
    rw [H.center,t.1,t.2] at z r
    rw [t.1,t.2,base,ite_eq_left rfl]
    rw [both_blank D.1 D.2.2.symm] at r ⊢
    simp only [sum3,forkPay,rate,discount] at r z ⊢
    omega
  have h : Xi L j = 3*base s j := by
    by_cases f : j=s
    · subst j; simp [base,H.center]
    simp [base,f,H.rest j f]
  rw [h] at r
  exact numeric a c (fun x y => t ⟨x,y⟩) r

end Ternary.Wagtail
