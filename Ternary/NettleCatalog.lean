import Ternary.NettleWidth

/-! A small necessary catalogue for twelve boxes, and two length-free three-axis laws. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 5700000
set_option maxRecDepth 4096

def extra12 : List P3 := [
  shape 0 0 0 4 3 0 0 5,
  shape 0 0 3 0 0 4 0 5,
  shape 0 3 0 0 0 0 4 5,
  shape 0 0 0 5 3 0 0 4,
  shape 0 0 0 4 3 1 0 4,
  shape 0 0 0 4 3 0 1 4,
  shape 0 0 3 1 0 4 0 4,
  shape 0 0 3 0 0 5 0 4,
  shape 0 0 3 0 0 4 1 4,
  shape 0 3 0 1 0 0 4 4,
  shape 0 3 0 0 0 1 4 4,
  shape 0 3 0 0 0 0 5 4]

def catalog : List P3 := small12 ++ extra12

theorem catalog_size : catalog.length = 67 := by decide +kernel

def legal (x : P3) := gate3 x && decide (c30 x = 0 →
    x.1.1.2 ≠ 1 ∧ x.1.2.1 ≠ 1 ∧ x.2.1.1 ≠ 1)

def visit (a r s z : Nat) (goal : P3 → Bool) :=
  upto (fun b => upto (fun c =>
    upto (fun d => upto (fun f =>
      let p := shape a b c d (r-b-c) f (s-d-f) z
      !legal p || goal p) (s-d)) s) (r-b)) r

theorem visit_use (goal : P3 → Bool) (u : P3) (h : legal u = true)
    (run : visit (c30 u) (c31 u) (c32 u) (c33 u) goal = true) : goal u = true := by
  obtain ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,g,z⟩ := u
  change Nat at a b c d e f g z
  simp only [visit, c30,c31,c32,c33] at run
  have hb := upto_use run (show b ≤ b+c+e by omega)
  have hc := upto_use hb (show c ≤ b+c+e-b by omega)
  have hd := upto_use hc (show d ≤ d+f+g by omega)
  have hf := upto_use hd (show f ≤ d+f+g-d by omega)
  simpa only [show b+c+e-b-c=e by omega, show d+f+g-d-f=g by omega, shape, h,
    Bool.not_true,Bool.false_or] using hf

private theorem interval12 {a b c z : Nat} (eq : a+b+c+z=12) (vol : 54<a+2*b+4*c+8*z)
    (res : (a+2*b)%4=2) (k : 54 ≤ 9*a+10*b+6*c) (t : 6 ≤ 3*a+2*b)
    (f : a=0 → b≠5) (g : a=2 → b=4 → 1≤c) :
    visit a b c z (fun p => decide (p ∈ extra12)) = true := by
  have band : (a=0 ∧ b=3 ∧ c=4 ∧ z=5) ∨ (a=0 ∧ b=3 ∧ c=5 ∧ z=4) ∨
      (a=2 ∧ b=0 ∧ c=6 ∧ z=4) ∨ (a=2 ∧ b=2 ∧ c=3 ∧ z=5) := by
    have u : a=0 ∨ a=2 ∨ a=4 ∨ a=6 := by omega
    rcases u with rfl|rfl|rfl|rfl <;> omega
  rcases band with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem twelve {A : List (Box 3)} (h : Modular A) (m : wt (raw3 A)=12) :
    raw3 A ∈ catalog := by
  apply List.mem_append.mpr
  by_cases good : Double A
  · exact .inl ((plane good).near m)
  have sz := m
  unfold wt at sz
  have hm : legal (raw3 A) = true := by
    rw [legal,test3 h,Bool.true_and]
    exact decide_eq_true (rows_raw h).2.2.2
  obtain ⟨p,q⟩ := layer3 h
  have vol : 54 < total A (fun x => 2^pairs x) :=
    Nat.lt_of_le_of_ne (Active.Modular.volume h) fun eq => good (at_min h eq.symm)
  rw [sum3table A (fun n => 2^n)] at vol
  apply Or.inr
  exact of_decide_eq_true (visit_use (fun x => decide (x ∈ extra12)) _ hm
    (interval12 sz (by
      simp only [Nat.pow_zero,Nat.reducePow,Nat.mul_one,P0] at vol ⊢; omega)
      (low3 h) p q (no_five h good m) (face h).residual.2))

/-- A point-free triple of single-axis boxes must see at least four
opposite edges if each spoke has at most two occurrences. -/
theorem fan {p q r : Nat} (h : grid3 0 3 0 0 p q r = true)
    (hp : p ≤ 2) (hq : q ≤ 2) : 4 ≤ r := by
  have test : ∀ i j : Fin 3, ∀ k : Fin 4, grid3 0 3 0 0 i.val j.val k.val = false := by
    decide +kernel
  apply Nat.le_of_not_gt
  intro hr
  have := test ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨r,hr⟩
  change grid3 0 3 0 0 p q r = false at this
  rw [h] at this
  contradiction

def perm034 (p q r : Nat) : Prop :=
    (p=0 ∧ q=3 ∧ r=4) ∨ (p=0 ∧ q=4 ∧ r=3) ∨ (p=3 ∧ q=0 ∧ r=4) ∨
    (p=3 ∧ q=4 ∧ r=0) ∨ (p=4 ∧ q=0 ∧ r=3) ∨ (p=4 ∧ q=3 ∧ r=0)

instance (p q r : Nat) : Decidable (perm034 p q r) := by unfold perm034; infer_instance

theorem seven {p q r : Nat} (h : grid3 2 0 0 0 p q r = true) :
    7 ≤ p+q+r ∧ (p+q+r = 7 → perm034 p q r) := by
  have test : ∀ i j k : Fin 8, i.val+j.val+k.val ≤ 7 →
      grid3 2 0 0 0 i.val j.val k.val = true → perm034 i.val j.val k.val := by
    decide +kernel
  by_cases he : p+q+r ≤ 7
  · have u := test ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨r,by omega⟩ he h
    refine ⟨?_,fun _ => u⟩
    change perm034 p q r at u
    unfold perm034 at u
    omega
  omega

end Ternary.Nettle
