import Ternary.NuthatchMargin

/-! All wedges admit a two-unit discount except a unit arm or two threes. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem margin (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0)
    (e : cells L s o i j k % 2 ≠ base s j) :
    3*cells L s o i j k + 3 ≤ 2*Xij L i j + 2*Xij L j k + 4*count L i j k := by
  by_cases a : i=s
  · subst i; rw [base,ite_eq_right D.1.symm] at e
    exact margin_centre H D q (by omega)
  by_cases b : k=s
  · subst k; rw [base,ite_eq_right D.2.2,cells_rev] at e
    have r : Distinct s j i := ⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩
    have g := margin_centre H r ((Xij_symm L s i).trans q) (by omega)
    rw [Xij_symm L s j,Xij_symm L j i] at g
    have eq : count L s j i = count L i j s := by unfold count; rw [cube13 s j]
    rw [eq] at g
    rw [cells_rev]; omega
  have h := row_mass L D
  have t : Xi L j = 3*base s j := by
    by_cases u : j=s
    · subst j; simp [base,H.center]
    simp [base,u,H.rest j u]
  rw [t] at h
  have r : base s j ≤ 1 := by unfold base; split <;> decide
  rw [both_blank a b] at e
  simp only [sum3] at h e
  omega

def cut (p r : Nat) := if 2 ≤ p ∧ 2 ≤ r ∧ ¬ (p=3 ∧ r=3) then 2 else 0
def wage (p r t : Nat) := rate p + rate r - cut p r + 2*t

theorem wage_rev (p r t : Nat) : wage p r t = wage r p t := by
  unfold wage cut; split <;> split <;> grind

theorem wage_one {p r t : Nat} (u : 3 ≤ p) : 2 ≤ wage p r t := by
  unfold wage cut rate; split <;> omega

theorem wage_two {p r t : Nat} (u : 3 ≤ p) (v : 3 ≤ r) : 4 ≤ wage p r t := by
  unfold wage cut rate; split <;> omega

theorem rounded {x y p r t : Nat} (hy : y ≤ 1)
    (a : 2 ≤ p) (b : 2 ≤ r) (c : ¬(p=3 ∧ r=3))
    (g : 3*x ≤ 3*y+2*p+2*r+4*t)
    (h : x%2 ≠ y → 3*x+3 ≤ 2*p+2*r+4*t) :
    x ≤ wage p r t + y := by
  have q : 2*p+2*r+4*t ≤ 3*wage p r t+4 := by
    rw [wage,cut,ite_eq_left ⟨a,b,c⟩]; unfold rate; omega
  have e : wage p r t % 2 = 0 := by
    rw [wage,cut,ite_eq_left ⟨a,b,c⟩]; unfold rate; omega
  by_cases z : x%2 = y
  · omega
  have := h z; omega

theorem sharp_wedge (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0)
    (a : 0 < Xij L i j) (c : 0 < Xij L j k) :
    cells L s o i j k ≤ wage (Xij L i j) (Xij L j k) (count L i j k) + base s j := by
  by_cases e : 2 ≤ Xij L i j ∧ 2 ≤ Xij L j k ∧ ¬(Xij L i j=3 ∧ Xij L j k=3)
  · have b : base s j ≤ 1 := by unfold base; split <;> decide
    have t : Xi L j = 3*base s j := by
      by_cases u : j=s
      · subst j; simp [base,H.center]
      simp [base,u,H.rest j u]
    apply rounded b e.1 e.2.1 e.2.2 _ (margin H D q)
    rw [← t]; exact all_cost H D q
  have z := wedge H D q a c
  rw [wage,cut,ite_eq_right e]; unfold forkPay at z; omega

end Ternary.Nuthatch
